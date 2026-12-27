------------------------------------------------------------------------
-- Fermat's Last Theorem for exponent 3
--
--   fermat-three      : x, y, z ≠ 0 in ℤ  ⇒  x³ + y³ ≠ z³
--   fermat-three-mul  : x^(3(k+1)) + y^(3(k+1)) ≠ z^(3(k+1))
--
-- Euler (1770) proved the case n = 3; the argument below is the
-- descent in ℤ[ω] of Ireland–Rosen, A Classical Introduction to Modern
-- Number Theory, 2nd ed., Chapter 17 (check exact section).
--
-- `NumberTheory.FermatThreeReduction` reduces the theorem to coprime x, y
-- with 3 ∣ z (hypothesis `Coprime3-div3`).  Here the hypothesis is
-- discharged from `NumberTheory.EisensteinDescent.no-solution`: the
-- embedding ι n = n + 0ω is a ring homomorphism ℤ → ℤ[ω]; it maps a
-- Bézout identity to one in ℤ[ω], and 3 ∣ z gives λ ∣ ι z
-- (`ρ⇒lam`, since ρ(ι z) = z).  Take the unit u = 1.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.FermatThree where

open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as ℤP
import Data.Integer.Divisibility.Signed as S
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)

open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; _⊗_; _⊕_; zeroQ; oneQ; _≋_; orderRing)
open import NumberTheory.EisensteinResidue using (ρ⇒lam)
import Algebra.CoprimePower orderRing as CQ
import Algebra.CoprimePower ℤP.+-*-commutativeRing as CZ
open import NumberTheory.EisensteinDescentSetup using (cb; scalar-mul; module RR; *c; +c; rf)
open import NumberTheory.EisensteinDescent using (no-solution-cb)
open import NumberTheory.FermatThreeReduction

-- the embedding ℤ → ℤ[ω]
ι : ℤ → Q
ι n = n +ω + 0

ι-⊕ : ∀ a b → ι a ⊕ ι b ≋ ι (a + b)
ι-⊕ a b = refl , refl

ι-⊗ : ∀ a b → ι a ⊗ ι b ≋ ι (a * b)
ι-⊗ a b = proj₁ s , trans (proj₂ s) (ℤP.*-zeroʳ a)
  where s = scalar-mul a b (+ 0)

ι-pow3 : ∀ n → cb (ι n) ≋ ι (CZ.pow n 3)
ι-pow3 n = RR.trans {cb (ι n)} {ι n ⊗ ι (n * n)} {ι (CZ.pow n 3)}
  (*c {ι n} {ι n} {ι n ⊗ ι n} {ι (n * n)} (rf (ι n)) (ι-⊗ n n))
  (RR.trans {ι n ⊗ ι (n * n)} {ι (n * (n * n))} {ι (CZ.pow n 3)}
    (ι-⊗ n (n * n))
    (sym (cong (n *_) (cong (n *_) (ℤP.*-identityʳ n))) , refl))

unit-one : CQ.Unit oneQ
unit-one = record { inv = oneQ ; inv-η = RR.*-identityˡ oneQ }

-- Bézout in ℤ gives Bézout in ℤ[ω]
ι-coprime : ∀ {x y} → CZ.Coprime x y → CQ.Coprime (ι x) (ι y)
ι-coprime {x} {y} (s , t , e) = ι s , ι t ,
  RR.trans {ι s ⊗ ι x ⊕ ι t ⊗ ι y} {ι (s * x) ⊕ ι (t * y)} {oneQ}
    (+c {ι s ⊗ ι x} {ι (s * x)} {ι t ⊗ ι y} {ι (t * y)} (ι-⊗ s x) (ι-⊗ t y))
    (RR.trans {ι (s * x) ⊕ ι (t * y)} {ι (s * x + t * y)} {oneQ} (ι-⊕ (s * x) (t * y)) (e , refl))

ι-nz : ∀ {z} → z ≢ + 0 → ι z ≋ zeroQ → ⊥
ι-nz z≢0 h = z≢0 (proj₁ h)

-- the hypothesis `Coprime3-div3` of `FermatThreeReduction.WithDescent`
coprime3-div3 : ∀ x y z → CZ.Coprime x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 →
                (Σ ℤ λ q → z ≡ q * + 3) → CZ.pow x 3 + CZ.pow y 3 ≢ CZ.pow z 3
coprime3-div3 x y z cop x≢0 y≢0 z≢0 (q , zq) e =
  no-solution-cb {ι x} {ι y} {oneQ} {ι z} (ι-coprime cop) unit-one (ι-nz z≢0)
    (ρ⇒lam (ι z) (S.divides q (trans (ℤP.+-identityʳ z) zq))) eq
  where
  eq : cb (ι x) ⊕ cb (ι y) ≋ oneQ ⊗ cb (ι z)
  eq = RR.trans {cb (ι x) ⊕ cb (ι y)} {ι (CZ.pow x 3) ⊕ ι (CZ.pow y 3)} {oneQ ⊗ cb (ι z)}
         (+c {cb (ι x)} {ι (CZ.pow x 3)} {cb (ι y)} {ι (CZ.pow y 3)} (ι-pow3 x) (ι-pow3 y))
         (RR.trans {ι (CZ.pow x 3) ⊕ ι (CZ.pow y 3)} {ι (CZ.pow z 3)} {oneQ ⊗ cb (ι z)}
           (RR.trans {ι (CZ.pow x 3) ⊕ ι (CZ.pow y 3)} {ι (CZ.pow x 3 + CZ.pow y 3)} {ι (CZ.pow z 3)}
              (ι-⊕ (CZ.pow x 3) (CZ.pow y 3)) (e , refl))
           (RR.trans {ι (CZ.pow z 3)} {cb (ι z)} {oneQ ⊗ cb (ι z)}
              (RR.sym {cb (ι z)} {ι (CZ.pow z 3)} (ι-pow3 z))
              (RR.sym {oneQ ⊗ cb (ι z)} {cb (ι z)} (RR.*-identityˡ (cb (ι z))))))

open WithDescent coprime3-div3 public using (fermat-three; fermat-three-mul)
