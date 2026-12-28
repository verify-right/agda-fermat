# agda-fermat

Fermat's Last Theorem for the exponents 3, 4 and 5, checked in Agda with
`--safe --without-K`. The proofs are constructive: no classical logic, no
postulates.

| Module | Result |
|---|---|
| `NumberTheory.FermatFour` | `x⁴ + y⁴ ≠ z²` and `x^(4(k+1)) + y^(4(k+1)) ≠ z^(4(k+1))` for nonzero integers; descent on primitive Pythagorean triples |
| `NumberTheory.FermatThree` | `x³ + y³ ≠ z³` and `x^(3(k+1)) + y^(3(k+1)) ≠ z^(3(k+1))` for nonzero integers; descent in ℤ[ω] |
| `NumberTheory.FermatNumbers` | `x^n + y^n ≠ z^n` for nonzero integers and n > 0 divisible by 3, 4 or 5 |
| `NumberTheory.BealSmallSignatures` | `xᵃ + yᵇ ≠ zᶜ` for nonzero integers with x, y coprime and exponents 3, 3, 4 or 3, 4, 4 in any order |
| `NumberTheory.FermatFive` | `x⁵ + y⁵ ≠ z⁵` and `x^(5(k+1)) + y^(5(k+1)) ≠ z^(5(k+1))` for nonzero integers; descent in ℤ[φ] |
| `NumberTheory.FermatFiveReduction` | reduction to coprime solutions with 5 ∣ z, from fifth powers modulo 25 |
| `NumberTheory.GoldenFifthPower`, `GoldenFifthPowerIdentities`, `GoldenDescent`, `GoldenDescentLemmas`, `FirstAdmissibleIdentities` | fifth roots, admissible elements and the descent step in ℤ[φ] |

`docs/THEOREM-INDEX.md` has the statement of each module.

## Exponent 3

`NumberTheory.FermatThree.fermat-three`: for nonzero integers x, y, z,
x³ + y³ ≠ z³. The proof follows Ireland and Rosen, *A Classical Introduction
to Modern Number Theory*, 2nd ed., Chapter 17 (check exact section), in four steps.

1. `FermatThreeReduction`: cubes mod 9 show that 3 divides x, y or z; after
   dividing by gcd(x, y) it suffices to treat coprime x, y with 3 ∣ z.
2. Work in ℤ[ω], ω² = −1 − ω, λ = 1 − ω, 3 = −ω²λ². Cubes of elements not
   divisible by λ are ±1 mod 3 (`EisensteinDescentMod3.unit-residue`), and
   units that are ±1 mod 3 equal ±1 (`EisensteinUnits`).
3. `EisensteinDescentStep.step`: if x³ + y³ = u z³ with x, y coprime, u a unit
   and λ ∣ z, write x + ω^i y = λ q_i. The q_i are pairwise coprime and
   q₀q₁q₂ = u z′³, so each q_i is a unit times a cube a³, b³, c³. The relation
   q₀ + ωq₁ + ω²q₂ = 0 gives b³ + V c³ = W a³ with V, W units; reduction
   mod 3 gives V = ±1. This is a new solution with N(a) < N(z).
4. `EisensteinDescent.no-solution` closes the descent by induction on N(z);
   `FermatThree` embeds ℤ → ℤ[ω] (3 ∣ z gives λ ∣ z, u = 1) and applies it.

The proof is constructive and uses `solve-∀` only for eight small integer
identities (`EisensteinDescentMod3`, `EisensteinDescentStep`).
`examples/scala` tests the coprimality claims of step 3 on random pairs
(`EisensteinDescentSpec`); the test is not a proof.

## Dependencies

The standard library 2.4,
[agda-linear-algebra](https://github.com/verify-right/agda-linear-algebra)
(`Algebra.CoprimePower`, `Algebra.Golden*`, `NumberTheory.PowerDivides`,
`NumberTheory.CoprimeSquare`, `NumberTheory.PythagoreanTriple`, the Gaussian
and Eisenstein Euclidean domains) and
[agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra)
(`Ring.QuadraticOrder`, `Algebra.EuclideanGCD`). Revisions are pinned in
`.github/workflows/agda.yml`.

The polynomial analogue (`Algebra.Polynomial.Fermat`) and the abc theorem for
polynomials are in agda-polynomial-algebra.

## Scala property tests

`examples/scala` has property tests of the identities in the descent for
exponent 5 (`sbt test`). They are tests, not proofs.

## Checking

    find src -name '*.agda' -print0 | xargs -0 -n1 agda --safe --without-K

Apache 2.0, see `LICENSE`.
