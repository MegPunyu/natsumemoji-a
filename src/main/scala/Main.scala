import java.nio.file._
import scala.collection.immutable._
import scala.util.chaining._
import Core._

object Main:
  import Geo._

  private final case class Ori(points: V[IP], bitmap: Bitmap)
  private final case class Oriented(loops: Loops, bits: Bits)

  private val profOrd: Ordering[Profile] = lex(_, _)

  @main def run(): Unit =
    val generatedLoops = Search.generateLoops
    val initialLoops = initialize(generatedLoops)
    val Oriented(_, bitmaps) = converge(initialLoops, MAX_PASSES)
    val outputPath = Paths.get(OUT_SVG).toAbsolutePath.normalize

    Render.writeGlyphSheetSvg(rankBits(bitmaps), outputPath)

  private def rankBits(bitmaps: V[Bitmap]): V[Bitmap] =
    bitmaps.zipWithIndex
      .map((bm, i) => simProf(bm)(bitmaps.patch(i, Nil, 1)) -> i -> bm)
      .sortBy(_.head)(using Ordering.Tuple2(using profOrd, Ordering.Int))
      .map(_.last)

  private def converge(
      base: Loops,
      remaining: I,
      prev: Option[Oriented] = None,
      prevOri: Option[V[Ori]] = None
  ): Oriented =
    if remaining <= 0
    then prev getOrElse Oriented(Vector.empty, Vector.empty)
    else
      val current = orientAll(base, prevOri)

      if prev.exists(_.loops == current.loops)
      then current
      else
        converge(
          base,
          remaining - 1,
          Some(current),
          Some(current.loops zip current.bits map Ori.apply)
        )

  private def bitKey: Bitmap => Sig =
    _.flatten.map(if _ then 1 else 0)

  private def orientations(points: V[IP]): V[Ori] =
    d4Ops(gridSize).iterator
      .map(mapPts(_)(points))
      .map(transformed => Ori(transformed, toBitmap(transformed)))
      .toVector

  private def pickCanon: V[IP] => Ori =
    orientations(_).minBy(_.bitmap pipe bitKey)(using sigOrd)

  private def canonBitsSig(points: V[IP]): Sig =
    d4Ops(gridSize).iterator
      .map(mapPts(_)(points) pipe toBitmap pipe bitKey)
      .min(using sigOrd)

  private def initialize: Loops => Loops =
    _.foldLeft(VectorMap.empty[Sig, Ori]): (acc, loop) =>
      canonBitsSig(loop) pipe: sig =>
        if acc.contains(sig)
        then acc
        else acc + (sig -> pickCanon(loop))
    .values.toVector
      .sortBy(_.bitmap pipe bitKey)(using sigOrd)
      .map(_.points)

  private def pickOri(existing: V[Bitmap]): V[IP] => Ori =
    orientations(_).maxBy(_.bitmap.pipe(simProf)(existing))(using profOrd)

  private def orientAll(base: Loops, prev: Option[V[Ori]]): Oriented =
    val prevOris = prev getOrElse:
      Vector.fill(base.size)(Ori(Vector.empty, Vector.empty))

    val identity = d4Ops(gridSize).head

    val allBitmaps = base.iterator
      .zip(prevOris)
      .map: (base, ori) =>
        if ori.bitmap.nonEmpty
        then ori.bitmap
        else toBitmap(mapPts(identity)(base))
      .toVector

    base.indices
      .foldLeft(allBitmaps -> Vector.empty[Ori]): (accState, idx) =>
        val currentBitmaps -> orientedAcc = accState
        val others = currentBitmaps.patch(idx, Nil, 1)
        val orientation = pickOri(others)(base(idx))
        val updatedBitmaps = currentBitmaps.updated(idx, orientation.bitmap)

        updatedBitmaps -> (orientedAcc :+ orientation)
      .pipe((_, ori) => Oriented(ori.map(_.points), ori.map(_.bitmap)))
