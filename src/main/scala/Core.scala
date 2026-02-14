object Core:

  final case class Point[A](x: A, y: A)
  final case class Segment(x1: D, y1: D, x2: D, y2: D)

  type I = Int
  type D = Double
  type B = Boolean
  type S = String
  type V[A] = Vector[A]
  type IP = Point[I]
  type DP = Point[D]
  type Seg = Segment
  type Node = (I, I)
  type Loops = V[V[IP]]
  type Bitmap = V[V[B]]
  type Bits = V[Bitmap]
  type Profile = V[D]
  type Sig = V[I]
  type PointOp = (I, I) => IP
  type Mat2 = (I, I, I, I)

  final val SIZE = 4
  final val MAX_PASSES = 50
  final val OUT_SVG = "glyphs.svg"
  final val SCALE = 10
  final val GAP = 1
  final val MARGIN = GAP
  final val STROKE = 1
  final val SERIF_HALF = 0.25
  final val SERIF_GAP = 1.5
  final val HALF = 0.5
  final val EPS = 1e-9

  final val BG = "white"
  final val TILE_BG = "#f7f7f7"
  final val FG = "#1f2937"

  final val RIGHT: IP = Point(1, 0)
  final val DOWN: IP = Point(0, 1)
  final val LEFT: IP = Point(-1, 0)
  final val UP: IP = Point(0, -1)
  final val CARDINAL: V[IP] = Vector(RIGHT, DOWN, LEFT, UP)
  final val DIR_COUNT = CARDINAL.size
  final val HALF_TURN = DIR_COUNT / 2
  final val VEC_DIR: Map[IP, I] = CARDINAL.zipWithIndex.toMap
  final val DIR_VEC: Map[I, IP] = VEC_DIR.map(_.swap)

  final val gridSize = SIZE + 2

  final val pointsIn: V[IP] =
    Vector.tabulate(gridSize * gridSize)(i => Point(i % gridSize, i / gridSize))

  def center: I => D = _ + HALF

  def center(node: Node): DP = Point(center(node.last), center(node.head))

  def edge: (Node, Node) => Set[Node] = Set(_, _)
