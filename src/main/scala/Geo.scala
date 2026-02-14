import scala.util.chaining._
import Core._

object Geo:
  private final case class Box(minX: D, maxX: D, minY: D, maxY: D):
    val width: D = maxX - minX
    val height: D = maxY - minY

    def hasArea: B = 0 < width && 0 < height

  private type Affine = (I, I, I, I, I, I)

  private val D4AffineOps: V[Affine] = Vector(
    (0, 0, 1, 0, 0, 1),
    (1, 0, 0, -1, 1, 0),
    (1, 1, -1, 0, 0, -1),
    (0, 1, 0, 1, -1, 0),
    (1, 0, -1, 0, 0, 1),
    (0, 1, 1, 0, 0, -1),
    (0, 0, 0, 1, 1, 0),
    (1, 1, 0, -1, -1, 0)
  )

  private val D4Matrices: V[Mat2] = D4AffineOps.map(_ drop 2)

  private def toDPoint(p: IP): DP = Point(p.x.toDouble, p.y.toDouble)

  def lex[A](a: V[A], b: V[A])(using ord: Ordering[A]): I =
    a.view
      .lazyZip(b)
      .map(ord.compare)
      .find(_ != 0)
      .getOrElse(Integer.compare(a.length, b.length))

  val sigOrd: Ordering[Sig] = lex(_, _)

  def d4Ops: I => V[PointOp] =
    _ - 1 pipe: n =>
      D4AffineOps map: (tx, ty, a, b, c, d) =>
        (x, y) => Point(a * x + b * y + tx * n, c * x + d * y + ty * n)

  def mapPts(t: PointOp):V[IP] =>  V[IP] =
    _ map { case Point(x, y) => t(x, y) }

  private def onSeg(p: DP)(p1: DP, p2: DP): B =
    val Point(x1, y1) -> Point(x2, y2) = p1 -> p2

    val within = LazyList(
      math.min(x1, x2) - EPS <= p.x,
      p.x <= math.max(x1, x2) + EPS,
      math.min(y1, y2) - EPS <= p.y,
      p.y <= math.max(y1, y2) + EPS
    ) forall identity

    if !within
    then false
    else math.abs((p.x - x1) * (y2 - y1) - (p.y - y1) * (x2 - x1)) <= EPS

  private def inPoly(polygon: V[IP])(p: DP): B =
    val edges = polygon.lazyZip(polygon.tail :+ polygon.head)

    if edges.exists((p1, p2) => onSeg(p)(toDPoint(p1), toDPoint(p2)))
    then true
    else
      edges.foldLeft(false): (inside, edge) =>
        val Point(x1, y1) -> Point(x2, y2) = edge
        val xAtY = (x2 - x1) * (p.y - y1) / (y2 - y1) + x1

        if (p.y < y1) == (p.y < y2) || xAtY <= p.x
        then inside
        else !inside

  private def emptyBitmap(size: I): Bitmap =
    Vector.fill(size, size)(false)

  private def boundsOf(points: V[IP]): Option[Box] =
    Option.when(points.nonEmpty):
      val xs = points.map(_.x.toDouble)
      val ys = points.map(_.y.toDouble)

      Box(xs.min, xs.max, ys.min, ys.max)

  def toBitmap(points: V[IP]): Bitmap =
    val bitmapSize = SIZE + 1
    val rendered = boundsOf(points)
      .filter(_.hasArea)
      .map: bounds =>
        val scaleX = bounds.width / bitmapSize
        val scaleY = bounds.height / bitmapSize

        Vector.tabulate(bitmapSize, bitmapSize): (row, col) =>
          inPoly(points):
            Point(
              bounds.minX + center(col) * scaleX,
              bounds.minY + center(row) * scaleY
            )

    rendered getOrElse emptyBitmap(bitmapSize)

  private def hammingSimilarity(b1: Bitmap)(b2: Bitmap): D =
    val total = b1.length * b1.head.length

    val same = b1.indices
      .flatMap(r => b1(r).indices.map(c => b1(r)(c) == b2(r)(c)))
      .count(identity)

    same.toDouble / total.toDouble

  def simProf(bitmap: Bitmap)(others: V[Bitmap]): V[D] =
    if others.isEmpty
    then Vector.empty
    else
      others
        .map(hammingSimilarity(bitmap))
        .sorted(using Ordering[D].reverse)
        .map(-_)

  private def canonLoopSig(moves: V[I]): V[I] =
    if moves.isEmpty
    then Vector.empty
    else
      val n = moves.length
      val rot = (0 until n).map(i => moves.drop(i) ++ moves.take(i)).toVector
      val rev = moves.reverse.map(m => (m + HALF_TURN) % DIR_COUNT)
      val revRot = (0 until n).map(i => rev.drop(i) ++ rev.take(i)).toVector

      (rot ++ revRot).min(using sigOrd)

  private def mulMat(v: IP): Mat2 => IP = (a, b, c, d) =>
    Point(a * v.x + b * v.y, c * v.x + d * v.y)

  private def mapMoves(moves: V[I], m: Mat2): V[I] =
    moves.map(mv => VEC_DIR(mulMat(DIR_VEC(mv))(m)))

  def d4Sig(moves: V[I]): V[I] =
    D4Matrices
      .map(mapMoves(moves, _) pipe canonLoopSig)
      .min(using sigOrd)
