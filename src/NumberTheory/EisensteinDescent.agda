------------------------------------------------------------------------
-- x³ + y³ = u z³ has no solution in ℤ[ω] with x, y coprime, u a unit,
-- z ≠ 0 and λ ∣ z, where λ = 1 − ω
--
-- Infinite descent on N(z) = `size z`.  A solution with λ ∣ z yields
-- another one (b, c, W, a) of the same kind with N(a) < N(z)
-- (`NumberTheory.EisensteinDescentStep.step`).  Strong induction on the
-- natural number N(z) (`Data.Nat.Induction.<-rec`) shows that no solution
-- exists.  The argument is Ireland–Rosen, Chapter 17 (check exact
-- section), Case 2 of the proof for exponent 3, with the unit u
-- carried along.
--
--   no-solution : x, y coprime, u a unit, z ≠ 0, λ ∣ z
--                 ⇒ x³ + y³ ≠ u z³.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinDescent where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Induction using (<-rec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_)

open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _⊗_; _⊕_; zeroQ; _≋_; orderRing)
open import NumberTheory.EisensteinGCD using (size)
open import NumberTheory.EisensteinResidue using (LamDivides; cube)
import Algebra.CoprimePower orderRing as CP
open import NumberTheory.EisensteinDescentSetup using (cb; cube≋cb; module RR)
open import NumberTheory.EisensteinDescentStep using (NewSol; step)

-- the statement with cb t = t (t t)
no-solution-cb : ∀ {x y u z} → CP.Coprime x y → CP.Unit u → ¬ z ≋ zeroQ → LamDivides z →
                 cb x ⊕ cb y ≋ u ⊗ cb z → ⊥
no-solution-cb {x} {y} {u} {z} = <-rec P rec (size z) {x} {y} {u} {z} refl
  where
  P : ℕ → Set
  P n = ∀ {x y u z} → size z ≡ n → CP.Coprime x y → CP.Unit u → ¬ z ≋ zeroQ →
        LamDivides z → cb x ⊕ cb y ≋ u ⊗ cb z → ⊥
  rec : ∀ n → (∀ {m} → m < n → P m) → P n
  rec n ih {x} {y} {u} {z} sz cop uu z≢0 lz eq = go (step {x} {y} {u} {z} cop uu z≢0 lz eq)
    where
    go : NewSol z → ⊥
    go N = ih (subst (size (NewSol.a N) <_) sz (NewSol.sm N)) refl
      (NewSol.cop N) (NewSol.uW N) (NewSol.a≢0 N) (NewSol.la N) (NewSol.eq N)

-- the statement with cube t = (t t) t
no-solution : ∀ x y z u → CP.Coprime x y → CP.Unit u → ¬ z ≋ zeroQ → LamDivides z →
              cube x ⊕ cube y ≋ u ⊗ cube z → ⊥
no-solution x y z u cop uu z≢0 lz eq = no-solution-cb {x} {y} {u} {z} cop uu z≢0 lz
  (RR.trans (RR.+-cong {cb x} {cube x} {cb y} {cube y} (RR.sym (cube≋cb x)) (RR.sym (cube≋cb y)))
    (RR.trans eq (RR.*-cong {u} {u} {cube z} {cb z} (RR.refl {u}) (cube≋cb z))))
