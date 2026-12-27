package fermat

/** The Eisenstein integers ℤ[ω], ω² = −1 − ω, as pairs a + bω.
  * Executable counterpart of NumberTheory.EisensteinResidue and EisensteinUnits.
  */
final case class Eisenstein(a: BigInt, b: BigInt):
  def +(o: Eisenstein): Eisenstein = Eisenstein(a + o.a, b + o.b)
  def unary_- : Eisenstein = Eisenstein(-a, -b)
  def *(o: Eisenstein): Eisenstein = Eisenstein(a * o.a - b * o.b, a * o.b + b * o.a - b * o.b)
  def cube: Eisenstein = this * this * this
  def norm: BigInt = a * a - a * b + b * b

  /** The residue ρ(a + bω) = a + b, reduced to {0, 1, 2}. */
  def rho: Int = (a + b).mod(3).toInt

  /** Both coordinates are divisible by 3. */
  def divisibleBy3: Boolean = a.mod(3) == 0 && b.mod(3) == 0

object Eisenstein:
  val one: Eisenstein = Eisenstein(1, 0)
  val omega: Eisenstein = Eisenstein(0, 1)
  /** λ = 1 − ω, of norm 3. */
  val lam: Eisenstein = Eisenstein(1, -1)
  def scalar(n: Int): Eisenstein = Eisenstein(n, 0)

  /** λ ∣ t, by trial division: t = q·λ has the solution q = (a − k) + kω with 3k = a + b. */
  def lamDivides(t: Eisenstein): Boolean = t.rho == 0

  /** All units of ℤ[ω] with coordinates in [−n, n], found by enumeration (norm 1). */
  def unitsInBox(n: Int): Seq[Eisenstein] =
    for a <- -n to n; b <- -n to n if Eisenstein(a, b).norm == 1 yield Eisenstein(a, b)
