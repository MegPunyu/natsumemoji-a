import scala.collection.immutable._
import scala.util.chaining._
import Core._

object Search:
  import Geo._

  private final case class Dfs(visited: Set[IP], path: V[IP], moves: V[I])

  private type RepMap = VectorMap[Sig, V[IP]]

  private def isAdj(a: IP, b: IP): B =
    math.abs(a.x - b.x) + math.abs(a.y - b.y) == 1

  private def inBounds(p: IP): B =
    0 <= p.x && p.x < gridSize && 0 <= p.y && p.y < gridSize

  private def nbrs(p: IP): V[IP] =
    CARDINAL.map(step => Point(p.x + step.x, p.y + step.y)) filter inBounds

  private def dir(a: IP, b: IP): I =
    VEC_DIR(Point(b.x - a.x, b.y - a.y))

  private def isConn(endpoint: IP, visited: Set[IP]): B =
    @annotation.tailrec
    def bfs(queue: Queue[IP], seen: Set[IP]): Set[IP] =
      if queue.isEmpty
      then seen
      else
        val p -> rest = queue.dequeue
        val next = nbrs(p).filterNot(nb => visited(nb) || seen(nb))

        bfs(rest enqueueAll next, seen ++ next)

    bfs(Queue(endpoint), Set(endpoint)) pipe: reachable =>
      pointsIn.forall(p => visited(p) || reachable(p))

  private def dead(visited: Set[IP], end: IP, start: IP): B =
    pointsIn exists: p =>
      LazyList(
        !visited(p),
        nbrs(p).count(nb => !visited(nb) || nb == end || nb == start) < 2
      ) forall identity

  def generateLoops: Loops =
    val total = gridSize * gridSize
    val start = Point(0, 0)
    val emptyReps: RepMap = VectorMap.empty

    def closeCycle(curr: IP, state: Dfs, reps: RepMap): RepMap =
      Option
        .when(isAdj(curr, start)):
          val closing = dir(curr, start)
          val loopMoves = state.moves :+ closing
          val sig = d4Sig(loopMoves)

          reps.updatedWith(sig)(_.orElse(Some(state.path)))
        .getOrElse(reps)

    def nextState(curr: IP, next: IP, state: Dfs): Option[Dfs] =
      Option
        .unless(state.visited(next)):
          val candidate = Dfs(
            state.visited + next,
            state.path :+ next,
            state.moves :+ dir(curr, next)
          )

          val valid = LazyList(
            isConn(next, candidate.visited),
            !dead(candidate.visited, next, start)
          ) forall identity

          Option.when(valid)(candidate)
        .flatten

    def dfs(curr: IP, depth: I, state: Dfs, reps: RepMap): RepMap =
      if depth == total
      then closeCycle(curr, state, reps)
      else
        nbrs(curr).foldLeft(reps): (acc, next) =>
          nextState(curr, next, state)
            .map(dfs(next, depth + 1, _, acc))
            .getOrElse(acc)

    val initialState = Dfs(Set(start), Vector(start), Vector.empty)

    dfs(start, 1, initialState, emptyReps).values.toVector
