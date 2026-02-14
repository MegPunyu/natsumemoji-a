import java.nio.file._
import scala.util.chaining._
import Core._

object Render:
  import SerifKind._

  private enum SerifKind { case OneSided, TwoSided }

  private final case class RunEnd(node: Node, opposite: Node, inner: Node)
  private final case class Edges(horizontal: Set[Node], vertical: Set[Node])

  private final case class Corners(
      bitmapDegree: Map[Node, I],
      roundableCorners: Map[Node, (Node, Node)],
      skippedEdges: Set[Set[Node]],
      arcConnectedNodes: Set[Node]
  )

  private final case class AxisBounds(min: D, max: D)
  private final case class SerifState(tips: V[DP], svg: V[S])
  private final case class StraightDraw(edges: Edges, svg: V[S])
  private final case class ArcDraw(svg: S, endpoints: V[DP])

  private type SK = SerifKind
  private type SS = SerifState
  private type SerifCandidate = (SK, Seg)
  private type SCs = V[SerifCandidate]
  private type OSC = Option[SerifCandidate]
  private type SD = StraightDraw

  private val order: Map[IP, I] =
    Vector(UP, RIGHT, DOWN, LEFT).zipWithIndex.toMap

  private def round6(v: D): D =
    math.round(v * 1_000_000d) / 1_000_000d

  private def fmt(v: D): S =
    round6(v) pipe: r =>
      if math.abs(r - r.round) < EPS
      then r.round.toString
      else BigDecimal(r).bigDecimal.stripTrailingZeros.toPlainString

  private def emitLine(seg: Seg): S =
    s"<line x1='${fmt(seg.x1)}' y1='${fmt(seg.y1)}' x2='${fmt(seg.x2)}' y2='${fmt(seg.y2)}' stroke='$FG' stroke-width='${fmt(STROKE)}' stroke-linecap='round'/>"

  private def emitPath(d: S): S =
    s"<path d='$d' fill='none' stroke='$FG' stroke-width='${fmt(STROKE)}' stroke-linecap='round' stroke-linejoin='round'/>"

  private def emitCircle(cx: D, cy: D, r: D): S =
    s"<circle cx='${fmt(cx)}' cy='${fmt(cy)}' r='${fmt(r)}' fill='$FG'/>"

  private def dist(a: DP, b: DP): D =
    math.hypot(a.x - b.x, a.y - b.y)

  private def mid(a: DP, b: DP): DP =
    Point((a.x + b.x) * HALF, (a.y + b.y) * HALF)

  private def serifTips(seg: Seg): SK => Vector[DP] =
    _ match
      case OneSided => Vector(Point(seg.x2, seg.y2))
      case TwoSided => Vector(Point(seg.x1, seg.y1), Point(seg.x2, seg.y2))

  private def canPlaceSerif(tips: V[DP]): (Seg, SK) => B =
    serifTips(_)(_).forall(t1 => tips.forall(t2 => SERIF_GAP <= dist(t1, t2)))

  private def serif(kind: SK, seg: Seg, state: SS): SS =
    SerifState(
      state.tips ++ serifTips(seg)(kind),
      state.svg :+ emitLine(seg)
    )

  private def splitSerif(seg: Seg): V[Seg] =
    def vec(a: D, b: D, c: D, d: D): V[Seg] =
      Vector(Segment(a, b, seg.x1, seg.y1), Segment(a, b, c, d))

    if math.abs(seg.x1 - seg.x2) <= EPS
    then vec(seg.x1, (seg.y1 + seg.y2) * HALF, seg.x1, seg.y2)
    else vec((seg.x1 + seg.x2) * HALF, seg.y1, seg.x2, seg.y1)

  private def placeOne(state: SS)(kind: SK, seg: Seg): SS =
    if canPlaceSerif(state.tips)(seg, kind)
    then serif(kind, seg, state)
    else state

  private def placeSerifs(twoSided: SCs): SCs => V[S] =
    _.foldLeft(SerifState(Vector.empty, Vector.empty)):
      placeOne(_).tupled(_)
    .pipe(twoSided.foldLeft(_)):
      case state -> (kind, seg) =>
        if canPlaceSerif(state.tips)(seg, kind)
        then serif(kind, seg, state)
        else splitSerif(seg).foldLeft(state)(placeOne(_)(OneSided, _))
    .svg

  private def runs(limit: I, hasEdge: I => B): V[(I, I)] =
    @annotation.tailrec
    def seekEnd(current: I): I =
      if current + 1 < limit && hasEdge(current + 1)
      then seekEnd(current + 1)
      else current

    def loop(index: I, acc: List[(I, I)]): List[(I, I)] =
      if limit <= index
      then acc.reverse
      else if !hasEdge(index)
      then loop(index + 1, acc)
      else seekEnd(index).pipe(end => loop(end + 1, (index, end) :: acc))

    loop(0, Nil).toVector

  private def heNodes: Node => V[Node] =
    _.pipe((r, c) => Vector((r, c), (r, c + 1)))

  private def veNodes: Node => V[Node] =
    _.pipe((r, c) => Vector((r, c), (r + 1, c)))

  private def drawSerifs(bm: Bitmap, c: Corners, edges: Edges): V[S] =
    val height -> width = bitmapSize(bm)
    val nodes = c.arcConnectedNodes

    val sd = edges.horizontal.toVector
      .flatMap(heNodes)
      .concat(edges.vertical.toVector flatMap veNodes)
      .groupMapReduce(identity)(_ => 1)(_ + _)

    def canAddSerif(node: Node): B =
      sd.getOrElse(node, 0) == 1 && !nodes(node)

    def allow(end: RunEnd, runLen: I): B =
      LazyList(
        canAddSerif(end.node),
        c.bitmapDegree.getOrElse(end.inner, 0) < 3,
        2 <= runLen || nodes(end.opposite)
      ) forall identity

    def clsAxis(center: D, bounds: AxisBounds, build: (D, D) => Seg): OSC =
      val length = SERIF_HALF * 2
      val negEnd = center - length
      val posEnd = center + length
      val negOk = bounds.min <= negEnd
      val posOk = posEnd <= bounds.max

      if negOk && posOk
      then Some(TwoSided -> build(negEnd, posEnd))
      else if negOk
      then Some(OneSided -> build(center, negEnd))
      else if posOk
      then Some(OneSided -> build(center, posEnd))
      else None

    val halfStroke = STROKE * HALF
    val yBounds = AxisBounds(halfStroke, height.toDouble - halfStroke)
    val xBounds = AxisBounds(halfStroke, width.toDouble - halfStroke)

    def clsV(row: I, col: I): OSC =
      center(col).pipe(x => clsAxis(center(row), yBounds, Segment(x, _, x, _)))

    def clsH(row: I, col: I): OSC =
      center(row).pipe(y => clsAxis(center(col), xBounds, Segment(_, y, _, y)))

    def candidate(cond: B, classify: => OSC): SCs =
      if cond then classify.toVector else Vector.empty

    def collect(
        outerLimit: I,
        innerLimit: I,
        hasEdge: (I, I) => B,
        runEnds: (I, I, I) => (RunEnd, RunEnd),
        classify: Node => OSC
    ): SCs =
      (0 until outerLimit)
        .flatMap: outer =>
          runs(innerLimit, hasEdge(outer, _)) flatMap: (startEdge, endEdge) =>
            val runLen = endEdge - startEdge + 1
            val a -> b = runEnds(outer, startEdge, endEdge)

            Vector(a, b) flatMap: end =>
              allow(end, runLen).pipe(candidate(_, classify(end.node)))
        .toVector

    val hc = collect(
      height,
      width - 1,
      (row, col) => edges.horizontal((row, col)),
      (row, startEdge, endEdge) =>
        RunEnd((row, startEdge), (row, endEdge + 1), (row, startEdge + 1))
          -> RunEnd((row, endEdge + 1), (row, startEdge), (row, endEdge)),
      clsV.tupled
    )

    val vc = collect(
      width,
      height - 1,
      (col, row) => edges.vertical((row, col)),
      (col, startEdge, endEdge) =>
        RunEnd((startEdge, col), (endEdge + 1, col), (startEdge + 1, col))
          -> RunEnd((endEdge + 1, col), (startEdge, col), (endEdge, col)),
      clsH.tupled
    )

    hc.concat(vc)
      .partition((kind, _) => kind == OneSided)
      .swap
      .pipe(placeSerifs(_)(_))

  private def bitmapSize(bitmap: Bitmap): (I, I) =
    bitmap.length -> bitmap.headOption.fold(0)(_.length)

  private def filledNodes(bitmap: Bitmap): V[Node] =
    bitmapSize(bitmap)
      .pipe: (height, width) =>
        for
          row <- 0 until height
          col <- 0 until width
          if bitmap(row)(col)
        yield (row, col)
      .toVector

  private def isFilled(bitmap: Bitmap)(row: I, col: I): B =
    bitmapSize(bitmap) pipe: (height, width) =>
      0 <= row && row < height && 0 <= col && col < width && bitmap(row)(col)

  private def orths(bitmap: Bitmap)(row: I, col: I): V[Node] =
    CARDINAL
      .map(step => (row + step.y, col + step.x))
      .filter(isFilled(bitmap).tupled)

  private def findCorners(bm: Bitmap): Corners =
    val nodes = filledNodes(bm)
    val adjacency = nodes.map(node => node -> orths(bm).tupled(node)).toMap
    val bitmapDegree = adjacency.view.mapValues(_.size).toMap

    def orth(node: Node, n1: Node, n2: Node): B =
      val row -> col = node
      val r1 -> c1 = n1
      val r2 -> c2 = n2

      (c1 - col) * (c2 - col) + (r1 - row) * (r2 - row) == 0

    val corners = nodes
      .flatMap: node =>
        adjacency(node) match
          case Vector(n1, n2) if orth(node, n1, n2) => Some(node -> (n1, n2))
          case _                                    => None
      .toMap

    val cornerPoints = corners.keySet.toSet

    val roundables = corners filter:
      case _ -> (n1, n2) =>
        !cornerPoints(n1) &&
        !cornerPoints(n2) &&
        bitmapDegree.getOrElse(n1, 0) <= 2 &&
        bitmapDegree.getOrElse(n2, 0) <= 2

    val arcConnectedNodes = roundables.values.foldLeft(Set.empty[Node]):
      case acc -> (n1, n2) => acc ++ Vector(n1, n2).filterNot(roundables.keySet)

    val skippedEdges = roundables.foldLeft(Set.empty[Set[Node]]):
      case acc -> (c, (n1, n2)) => acc + edge(c, n1) + edge(c, n2)

    Corners(bitmapDegree, roundables, skippedEdges, arcConnectedNodes)

  private def drawStraights(bm: Bitmap, skip: Set[Set[Node]]): SD =
    val height -> width = bitmapSize(bm)
    val nodes = filledNodes(bm)

    def collect(
        hasNeighbor: Node => B,
        neighborOf: Node => Node,
        toSeg: Node => Seg
    ): V[(Node, Seg)] =
      nodes flatMap: node =>
        Option
          .when(hasNeighbor(node) && !skip(edge(node, neighborOf(node)))):
            node -> toSeg(node)
          .toVector

    val horizontal = collect(
      (r, c) => c + 1 < width && bm(r)(c + 1),
      (r, c) => (r, c + 1),
      (r, c) => Segment(center(c), center(r), center(c + 1), center(r))
    )

    val vertical = collect(
      (r, c) => r + 1 < height && bm(r + 1)(c),
      (r, c) => (r + 1, c),
      (r, c) => Segment(center(c), center(r), center(c), center(r + 1))
    )

    val hNodes -> hSegs = horizontal.unzip
    val vNodes -> vSegs = vertical.unzip

    StraightDraw(
      Edges(hNodes.toSet, vNodes.toSet),
      hSegs concat vSegs map emitLine
    )

  private def drawArcs(corners: Corners): V[S] =
    def arcEndpoint(corner: Node, neighbor: Node): DP =
      if corners.roundableCorners.keySet(neighbor)
      then mid(center(corner), center(neighbor))
      else center(neighbor)

    def sweepFor(corner: Node, n1: Node, n2: Node): I =
      val cr -> cc = corner
      val r1 -> c1 = n1
      val r2 -> c2 = n2
      val d1 = Point(c1 - cc, r1 - cr)
      val d2 = Point(c2 - cc, r2 - cr)
      val clockwiseStep = (order(d2) - order(d1) + DIR_COUNT) % DIR_COUNT

      if clockwiseStep == 1 then 0 else 1

    def arc(corner: Node, n1: Node, n2: Node): ArcDraw =
      val Point(x1, y1) = arcEndpoint(corner, n1)
      val Point(x2, y2) = arcEndpoint(corner, n2)
      val sw = sweepFor(corner, n1, n2)
      val path = s"M ${fmt(x1)} ${fmt(y1)} A 1 1 0 0 $sw ${fmt(x2)} ${fmt(y2)}"

      ArcDraw(emitPath(path), Vector(Point(x1, y1), Point(x2, y2)))

    val arcData = corners.roundableCorners.toVector.map:
      case corner -> (n1, n2) => arc(corner, n1, n2)

    val arcSvg = arcData.map(_.svg)
    val arcEndpoints = arcData.flatMap(_.endpoints)

    val endpointCounts = arcEndpoints.view
      .groupBy(p => round6(p.x) -> round6(p.y))
      .mapValues(p => (p.size, p.map(_.x).sum, p.map(_.y).sum))

    val joints = endpointCounts.values.collect:
      case (count, sumX, sumY) if 2 <= count =>
        emitCircle(sumX / count, sumY / count, STROKE * HALF)

    arcSvg ++ joints

  private def drawGlyph(bm: Bitmap): S =
    val cornerData = findCorners(bm)
    val straights = drawStraights(bm, cornerData.skippedEdges)
    val arcs = drawArcs(cornerData)
    val serifs = drawSerifs(bm, cornerData, straights.edges)

    Vector(straights.svg, arcs, serifs).flatten.mkString

  private def packGrid(n: I): (I, I) =
    if n <= 0
    then 0 -> 0
    else
      (1 to n)
        .map: cols =>
          val rows = (n + cols - 1) / cols
          val diff = math.abs(rows - cols)
          val waste = rows * cols - n

          (diff, waste, cols, rows)
        .min
        .pipe((_, _, cols, rows) => cols -> rows)

  private def renderTile(cols: I, tileUnits: I)(bm: Bitmap, idx: I): S =
    val x = MARGIN + (idx % cols) * (tileUnits + GAP)
    val y = MARGIN + (idx / cols) * (tileUnits + GAP)

    Seq(
      s"<g transform='translate($x,$y)'>",
      s"<rect x='0' y='0' width='$tileUnits' height='$tileUnits' fill='$TILE_BG' />",
      drawGlyph(bm),
      "</g>"
    ).mkString

  def writeGlyphSheetSvg(bitmaps: V[Bitmap], outputPath: Path): Unit =
    val total = bitmaps.length
    val cols -> rows = packGrid(total)
    val tileUnits = SIZE + 1
    val canvasWidth = MARGIN * 2 + tileUnits * cols + GAP * (cols - 1)
    val canvasHeight = MARGIN * 2 + tileUnits * rows + GAP * (rows - 1)
    val body = bitmaps.zipWithIndex.map(renderTile(cols, tileUnits).tupled)

    val svg = Seq(
      s"<?xml version='1.0' encoding='UTF-8'?>",
      s"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 $canvasWidth $canvasHeight' width='${canvasWidth * SCALE}' height='${canvasHeight * SCALE}'>",
      s"<rect x='0' y='0' width='$canvasWidth' height='$canvasHeight' fill='$BG' />",
      body.mkString,
      "</svg>"
    ).mkString

    Files.createDirectories(outputPath.getParent)
    Files.writeString(outputPath, svg)
