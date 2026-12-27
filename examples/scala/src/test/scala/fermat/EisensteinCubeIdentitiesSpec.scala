package fermat

import zio.test.*

/** Property tests for the identities of NumberTheory.EisensteinCubeIdentities.
  * They test agreement with the Agda statements on random integer coordinates; they are not proofs.
  */
object EisensteinCubeIdentitiesSpec extends ZIOSpecDefault:
  /** a + bω in ℤ[ω], ω² = −1 − ω. */
  private final case class E(a: BigInt, b: BigInt):
    def +(o: E): E = E(a + o.a, b + o.b)
    def unary_- : E = E(-a, -b)
    def -(o: E): E = this + -o
    def *(o: E): E = E(a * o.a - b * o.b, a * o.b + b * o.a - b * o.b)
    def cube: E = this * (this * this)
    def norm: BigInt = a * a - a * b + b * b

  private val one   = E(1, 0)
  private val zero  = E(0, 0)
  private val omega = E(0, 1)
  private val om2   = omega * omega
  private val lam   = one - omega
  private val units = List(one, -one, omega, -omega, om2, -om2)

  /** The exact quotient t/λ: t = (c + dω)(1 − ω) with 3d = a + b and c = a − d. */
  private def overLam(t: E): E =
    val d = (t.a + t.b) / 3
    E(t.a - d, d)

  private val int  = Gen.int(-1000, 1000).map(BigInt(_))
  private val elem = int.zip(int).map((a, b) => E(a, b))
  private val unit = Gen.fromIterable(units)

  def spec = suite("Identities of ℤ[ω] for exponent three")(
    test("ω² = −1 − ω, ω³ = 1, 1 + ω + ω² = 0")(
      assertTrue(om2 == -one - omega, omega * om2 == one, one + omega + om2 == zero)
    ),
    test("x³ + y³ = (x + y)(x + ωy)(x + ω²y)")(
      check(elem, elem)((x, y) =>
        assertTrue(x.cube + y.cube == (x + y) * (x + omega * y) * (x + om2 * y))
      )
    ),
    test("(x + y) + ω(x + ωy) + ω²(x + ω²y) = 0")(
      check(elem, elem)((x, y) =>
        assertTrue((x + y) + omega * (x + omega * y) + om2 * (x + om2 * y) == zero)
      )
    ),
    test("replacing y by ωy permutes the factors cyclically and keeps y³")(
      check(elem, elem)((x, y) =>
        assertTrue(
          x + omega * (omega * y) == x + om2 * y,
          x + om2 * (omega * y) == x + y,
          (omega * y).cube == y.cube
        )
      )
    ),
    test("x + y, x + ωy, x + ω²y are divisible by λ when x = λq₀ − y, and q₀ − q₁ = y, q₀ − q₂ = −ω²y, q₁ − q₂ = ωy")(
      check(elem, elem)((q0, y) =>
        val x  = lam * q0 - y
        val q1 = overLam(x + omega * y)
        val q2 = overLam(x + om2 * y)
        assertTrue(
          lam * q1 == x + omega * y,
          lam * q2 == x + om2 * y,
          q0 - q1 == y,
          q0 - q2 == -om2 * y,
          q1 - q2 == omega * y,
          x == lam * q0 - y
        )
      )
    ),
    test("b³ + v c³ − w a³ = ω²η₁⁻¹ (η₀a³ + ωη₁b³ + ω²η₂c³) with v = ωη₂η₁⁻¹, w = −η₀(ωη₁)⁻¹")(
      check(unit, unit, unit, elem, elem, elem)((e0, e1, e2, a, b, c) =>
        val i = units.find(_ * e1 == one).get
        val j = om2 * i
        val v = omega * (e2 * i)
        val w = -(e0 * j)
        val r = (e0 * a.cube + (omega * e1) * b.cube) + (om2 * e2) * c.cube
        assertTrue((omega * e1) * j == one, b.cube + v * c.cube - w * a.cube == j * r)
      )
    ),
    test("N(λ) = 3, 3 = −ω²λ², N(λz) = 3N(z), N(a³) = N(a)³, units have norm 1")(
      check(elem)(z =>
        assertTrue(
          lam.norm == 3,
          E(3, 0) == -om2 * (lam * lam),
          (lam * z).norm == 3 * z.norm,
          z.cube.norm == z.norm * z.norm * z.norm,
          units.forall(_.norm == 1)
        )
      )
    ),
    test("λ is a non-zero-divisor: λd = λe implies d = e")(
      check(elem, elem)((d, e) => assertTrue((lam * d == lam * e) == (d == e)))
    )
  )
