------------------------------------------------------------------------
-- Fermat's equation xⁿ + yⁿ = zⁿ has no solution in nonzero integers
-- when n > 0 is divisible by 3, 4 or 5.
--
-- Combines `fermat-three-mul` (`NumberTheory.FermatThree`),
-- `fermat-four` (`NumberTheory.FermatFour`) and `fermat-five-mul`
-- (`NumberTheory.FermatFive`).  If d ∣ n and n > 0 then n = d (k + 1),
-- and xⁿ = (x^(k+1))^d; each theorem is stated for exponents d (k + 1).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.FermatNumbers where

open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
import Data.Integer.Properties as ZP
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP

import NumberTheory.FermatThree as F3
import NumberTheory.FermatFour as F4
import NumberTheory.FermatFive as F5

-- d ∣ n and n > 0 give n = d (k + 1)
multiple : ∀ {d n} → 0 < n → d ∣ n → Σ ℕ λ k → n ≡ d * suc k
multiple {d} {zero} () _
multiple {d} {suc n} _ (divides zero ())
multiple {d} {n} _ (divides (suc k) eq) = k , trans eq (NP.*-comm (suc k) d)

fermat-345 : ∀ n x y z → 0 < n → (3 ∣ n ⊎ 4 ∣ n ⊎ 5 ∣ n) →
             x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → CP.pow x n + CP.pow y n ≢ CP.pow z n
fermat-345 n x y z n>0 (inj₁ d) x≢0 y≢0 z≢0 with multiple n>0 d
... | k , refl = F3.fermat-three-mul k x y z x≢0 y≢0 z≢0
fermat-345 n x y z n>0 (inj₂ (inj₁ d)) x≢0 y≢0 z≢0 with multiple n>0 d
... | k , refl = F4.fermat-four k x y z x≢0 y≢0
fermat-345 n x y z n>0 (inj₂ (inj₂ d)) x≢0 y≢0 z≢0 with multiple n>0 d
... | k , refl = F5.fermat-five-mul k x y z x≢0 y≢0 z≢0
