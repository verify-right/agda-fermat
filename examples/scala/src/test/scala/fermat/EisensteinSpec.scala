package fermat

import zio.test.*

object EisensteinSpec extends ZIOSpecDefault:
  private val bound = BigInt(1000)
  private val int   = Gen.bigInt(-bound, bound)
  private val eis   = int.zip(int).map((a, b) => Eisenstein(a, b))

  def spec = suite("Eisenstein residues modulo λ = 1 − ω")(
    test("ω² = −1 − ω and N λ = 3")(
      assertTrue(Eisenstein.omega * Eisenstein.omega == -Eisenstein.one + -Eisenstein.omega, Eisenstein.lam.norm == 3)
    ),
    test("ρ is a ring homomorphism to ℤ/3")(
      check(eis, eis)((x, y) =>
        assertTrue(
          (x + y).rho == (x.rho + y.rho) % 3,
          (x * y).rho == (x.rho * y.rho) % 3,
          (x * y).a + (x * y).b == (x.a + x.b) * (y.a + y.b) - x.b * y.b * 3
        )
      )
    ),
    test("λ ∣ t exactly when ρ(t) = 0: t = q·λ for q = (a − k) + kω, 3k = a + b")(
      check(eis)(t =>
        val k = (t.a + t.b) / 3
        assertTrue(
          Eisenstein.lamDivides(t) == ((t.a + t.b).mod(3) == 0),
          !Eisenstein.lamDivides(t) || Eisenstein(t.a - k, k) * Eisenstein.lam == t
        )
      )
    ),
    test("λ is prime: λ ∣ s·t implies λ ∣ s or λ ∣ t")(
      check(eis, eis)((s, t) =>
        assertTrue(!Eisenstein.lamDivides(s * t) || Eisenstein.lamDivides(s) || Eisenstein.lamDivides(t))
      )
    ),
    test("ρ(t³) = ρ(t)")(check(eis)(t => assertTrue(t.cube.rho == t.rho))),
    test("t³ = ρ(t)³ − 3(a²b + 2ab²) + 3ab(a − b)ω")(
      check(eis)(t =>
        val r = t.a + t.b
        assertTrue(
          t.cube.a == r * r * r - 3 * (t.a * t.a * t.b + 2 * t.a * t.b * t.b),
          t.cube.b == 3 * t.a * t.b * (t.a - t.b)
        )
      )
    ),
    test("ρ(t) = ±1 implies t³ ≡ ±1 (mod 3)")(
      check(eis)(t =>
        assertTrue(
          t.rho != 1 || (t.cube + -Eisenstein.one).divisibleBy3,
          t.rho != 2 || (t.cube + Eisenstein.one).divisibleBy3
        )
      )
    ),
    test("λ ∣ t implies 3 ∣ t³")(check(eis)(t => assertTrue(t.rho != 0 || t.cube.divisibleBy3))),
    test("a unit that is ±1 mod 3 equals ±1 (all units with coordinates in [−60, 60])")({
      val units = Eisenstein.unitsInBox(60)
      assertTrue(
        units.size == 6,
        units.filter(v => (v + -Eisenstein.one).divisibleBy3) == Seq(Eisenstein.one),
        units.filter(v => (v + Eisenstein.one).divisibleBy3) == Seq(-Eisenstein.one)
      )
    })
  )
