{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- xᵃ + yᵇ = zᶜ for exponents 3, 3, 4 and 3, 4, 4
--
-- For each of the six orders of exponents (a, b, c),
--
--   (3,3,4)  (3,4,3)  (4,3,3)  (3,4,4)  (4,3,4)  (4,4,3),
--
-- there are no nonzero integers x, y, z with x, y coprime and
-- xᵃ + yᵇ = zᶜ.
--
-- Assumptions.  Only x and y are assumed coprime; the equation then makes
-- x, y, z pairwise coprime (`coprime-to-sum`).  Coprimality cannot be
-- dropped: 2³ + 2³ = 2⁴.
--
-- Moving terms and using (−t)³ = −t³ leaves three equations:
--   x³ + y³ = z⁴   `no-cube-sum-fourth`
--   x⁴ − y⁴ = z³   `no-fourth-minus-fourth`
--   x⁴ + y⁴ = z³   `no-fourth-fourth-cube`
--
-- Corresponding Lean statements: `exclude334` and `exclude344` in
-- OAI/NumberTheory/Beal/SmallSignatures.lean of the openai_math repository.
-- That development cites N. Bruin, "On Powers as Sums of Two Cubes", for
-- earlier work on exponents 3, 3, 4.
------------------------------------------------------------------------
module NumberTheory.BealSmallSignatures where

open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (suc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.IntegerResidues using (by1)
open import NumberTheory.CoprimeFactors using (coprime-swap; coprime-shift; coprime-factors; coprime-times)
open import NumberTheory.CubeSumFourth using (no-cube-sum-fourth)
open import NumberTheory.FourthMinusFourth using (no-fourth-minus-fourth)
open import NumberTheory.FourthFourthCube using (no-fourth-fourth-cube)

private
  cube : ∀ x → CP.pow x 3 ≡ x * (x * x)
  cube x = cong (λ u → x * (x * u)) (ZP.*-identityʳ x)

  fourth : ∀ x → CP.pow x 4 ≡ x * x * (x * x)
  fourth x = trans (cong (x *_) (cube x)) (sym (ZP.*-assoc x x (x * x)))

  coprime-pow : ∀ {x y} n → Coprime x y → Coprime x (CP.pow y (suc n))
  coprime-pow {x} {y} 0 c = coprime-factors {x} {y} {x} {y * + 1} (+ 1) (+ 1) (sym (ZP.*-identityʳ x)) (sym (trans (ZP.*-identityʳ (y * + 1)) (ZP.*-identityʳ y))) c
  coprime-pow {x} {y} (suc n) c = coprime-times {x} {y} {CP.pow y (suc n)} c (coprime-pow {x} {y} n c)

  neg-nonzero : ∀ {x} → x ≢ + 0 → - x ≢ + 0
  neg-nonzero {x} n e = n (trans (sym (ZP.neg-involutive x)) (cong -_ e))

  neg-right : ∀ {a b} → Coprime a b → Coprime a (- b)
  neg-right {a} {b} = coprime-factors {a} {b} {a} { - b} (+ 1) (- + 1) (sym (ZP.*-identityʳ a)) (solve (b ∷ []))

-- x is coprime to z when xᵃ + yᵇ = zᶜ with a, b, c ≥ 1 and x, y coprime
coprime-to-sum : ∀ a b c x y z → Coprime x y →
  CP.pow x (suc a) + CP.pow y (suc b) ≡ CP.pow z (suc c) → Coprime x z
coprime-to-sum a b c x y z x⊥y e = coprime-factors {x} {CP.pow z (suc c)} {x} {z} (+ 1) (CP.pow z c) (sym (ZP.*-identityʳ x)) refl
  (coprime-shift {x} {CP.pow z (suc c)} (CP.pow y (suc b)) (CP.pow x a) (trans (sym e) (rearrange (CP.pow x a) (CP.pow y (suc b)))) (coprime-pow {x} {y} b x⊥y))
  where
  rearrange : ∀ p q → x * p + q ≡ q + p * x
  rearrange p q = solve (x ∷ p ∷ q ∷ [])

------------------------------------------------------------------------
-- Exponents 3, 3, 4

no-334 : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → Coprime x y → CP.pow x 3 + CP.pow y 3 ≢ CP.pow z 4
no-334 x y z x≢0 y≢0 z≢0 x⊥y e =
  no-cube-sum-fourth x y z x≢0 y≢0 z≢0 x⊥y (trans (sym (cong₂ _+_ (cube x) (cube y))) (trans e (fourth z)))

no-343 : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → Coprime x y → CP.pow x 3 + CP.pow y 4 ≢ CP.pow z 3
no-343 x y z x≢0 y≢0 z≢0 x⊥y e =
  no-cube-sum-fourth z (- x) y z≢0 (neg-nonzero {x} x≢0) y≢0
    (neg-right {z} {x} (coprime-swap {x} {z} (coprime-to-sum 2 3 2 x y z x⊥y e)))
    (move x y z (trans (sym (cong₂ _+_ (cube x) (fourth y))) (trans e (cube z))))
  where
  move : ∀ x y z → x * (x * x) + y * y * (y * y) ≡ z * (z * z) → z * (z * z) + - x * (- x * - x) ≡ y * y * (y * y)
  move x y z h = by1 (ℤ.-[1+ 0 ]) h (solve (x ∷ y ∷ z ∷ []))

no-433 : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → Coprime x y → CP.pow x 4 + CP.pow y 3 ≢ CP.pow z 3
no-433 x y z x≢0 y≢0 z≢0 x⊥y e =
  no-343 y x z y≢0 x≢0 z≢0 (coprime-swap {x} {y} x⊥y) (trans (ZP.+-comm (CP.pow y 3) (CP.pow x 4)) e)

------------------------------------------------------------------------
-- Exponents 3, 4, 4

no-344 : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → Coprime x y → CP.pow x 3 + CP.pow y 4 ≢ CP.pow z 4
no-344 x y z x≢0 y≢0 z≢0 x⊥y e =
  no-fourth-minus-fourth z y x z≢0 y≢0 x≢0
    (coprime-swap {y} {z} (coprime-to-sum 3 2 3 y x z (coprime-swap {x} {y} x⊥y) (trans (ZP.+-comm (CP.pow y 4) (CP.pow x 3)) e)))
    (move x y z (trans (sym (cong₂ _+_ (cube x) (fourth y))) (trans e (fourth z))))
  where
  move : ∀ x y z → x * (x * x) + y * y * (y * y) ≡ z * z * (z * z) → z * z * (z * z) + - (y * y * (y * y)) ≡ x * (x * x)
  move x y z h = by1 (ℤ.-[1+ 0 ]) h (solve (x ∷ y ∷ z ∷ []))

no-434 : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → Coprime x y → CP.pow x 4 + CP.pow y 3 ≢ CP.pow z 4
no-434 x y z x≢0 y≢0 z≢0 x⊥y e =
  no-344 y x z y≢0 x≢0 z≢0 (coprime-swap {x} {y} x⊥y) (trans (ZP.+-comm (CP.pow y 3) (CP.pow x 4)) e)

no-443 : ∀ x y z → x ≢ + 0 → y ≢ + 0 → Coprime x y → CP.pow x 4 + CP.pow y 4 ≢ CP.pow z 3
no-443 x y z x≢0 y≢0 x⊥y e =
  no-fourth-fourth-cube x y z x≢0 y≢0 x⊥y (trans (sym (cong₂ _+_ (fourth x) (fourth y))) (trans e (cube z)))
