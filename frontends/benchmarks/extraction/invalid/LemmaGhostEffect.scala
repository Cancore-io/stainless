import stainless.annotation._

object LemmaGhostEffect {
  case class Box(var value: BigInt)

  // @ghost functions cannot mutate non-ghost state
  @ghost def lem(b: Box): Unit = {
    b.value = 0
  }
}
