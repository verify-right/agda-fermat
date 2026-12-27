package fermat

import zio.test.*

/** Property tests of the coprimality claims in NumberTheory.EisensteinDescentStep (step 3 of the
  * descent for x³ + y³ = u z³). They test agreement with the Agda statements on random coordinates;
  * they are not proofs.
  *
  * For x, y coprime in ℤ[ω] with λ = 1 − ω dividing x + y, put x + ω^i y = λ q_i. Then the q_i are
  * pairwise coprime (`Pairwise.cop₀₁`, `cop₀₂`, `cop₁₂`), and λ divides exactly one q_i (`one-of-three`
  * gives at least one; `lam-common` and coprimality give at most one).
  */
object EisensteinDescentSpec extends ZIOSpecDefault:
  private final case class E(a: BigInt, b: BigInt):
    def +(o: E): E = E(a + o.a, b + o.b)
    def unary_- : E = E(-a, -b)
    def -(o: E): E = this + -o
    def *(o: E): E = E(a * o.a - b * o.b, a * o.b + b * o.a - b * o.b)
    def norm: BigInt = a * a - a * b + b * b
    def conj: E = E(a - b, -b)
    def isZero: Boolean = a == 0 && b == 0
    /** λ ∣ t iff 3 ∣ a + b. */
    def lamDivides: Boolean = (a + b) % 3 == 0

  private val one   = E(1, 0)
  private val omega = E(0, 1)
  private val om2   = omega * omega
  private val lam   = one - omega

  /** Nearest integer to n/d for d > 0. */
  private def divRound(n: BigInt, d: BigInt): BigInt =
    val m = 2 * n + d
    (m - ((m % (2 * d)) + 2 * d) % (2 * d)) / (2 * d)

  /** Euclidean remainder in ℤ[ω]: a − b·round(a b̄ / N b). */
  private def rem(a: E, b: E): E =
    val num = a * b.conj
    val n   = b.norm
    a - b * E(divRound(num.a, n), divRound(num.b, n))

  @annotation.tailrec
  private def gcd(a: E, b: E): E = if b.isZero then a else gcd(b, rem(a, b))

  private def coprime(a: E, b: E): Boolean = gcd(a, b).norm == 1

  /** t / λ for λ ∣ t: t = (c + dω)(1 − ω) with 3d = a + b and c = a − d. */
  private def overLam(t: E): E =
    val d = (t.a + t.b) / 3
    E(t.a - d, d)

  private val int  = Gen.int(-60, 60).map(BigInt(_))
  private val elem = int.zip(int).map((a, b) => E(a, b))

  /** Coprime pairs with λ ∣ x + y. */
  private val pairs = elem.zip(elem).filter((x, y) => (x + y).lamDivides && coprime(x, y))

  def spec = suite("Quotients of x + ω^i y by λ")(
    test("q₀, q₁, q₂ are pairwise coprime")(
      check(pairs) { (x, y) =>
        val q = List(x + y, x + omega * y, x + om2 * y).map(overLam)
        assertTrue(
          coprime(q(0), q(1)),
          coprime(q(0), q(2)),
          coprime(q(1), q(2))
        )
      }
    ),
    test("λ divides exactly one q_i when λ ∤ y")(
      check(pairs.filter((_, y) => !y.lamDivides)) { (x, y) =>
        val q = List(x + y, x + omega * y, x + om2 * y).map(overLam)
        assertTrue(q.count(_.lamDivides) == 1)
      }
    ),
    test("q₀ − q₁ = y and q₁ − q₂ = ωy")(
      check(pairs) { (x, y) =>
        val q = List(x + y, x + omega * y, x + om2 * y).map(overLam)
        assertTrue(q(0) - q(1) == y, q(1) - q(2) == omega * y)
      }
    )
  )
