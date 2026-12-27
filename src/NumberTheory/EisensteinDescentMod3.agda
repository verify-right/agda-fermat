------------------------------------------------------------------------
-- Residues modulo λ for the Eisenstein descent of x³ + y³ = u z³
--
-- Two facts about ℤ[ω] modulo λ = 1 − ω (so ℤ[ω]/λ = ℤ/3 via ρ(a + bω) = a + b):
--
--   * `unit-residue`: if λ ∤ t then t³ ≡ 1 or t³ ≡ −1 (mod 3),
--     coordinatewise (`Div3`);
--   * `one-of-three`: if q₀ − q₁ = y and q₀ − q₂ = (−ω²) y with λ ∤ y,
--     then λ divides at least one of q₀, q₁, q₂.
--
-- Each is reduced to an integer statement: a³ ≡ a (mod 3) and
-- Euclid's lemma for 3.  The ring identities `cube-factor`, `cube-unit`,
-- `triple-factor` over ℤ are proved by `solve-∀`.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 17 (check exact section).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinDescentMod3 where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Integer.Divisibility.Signed as S
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; re; im; _⊗_; _⊕_; ⊖_; zeroQ; oneQ; _≋_)
open import NumberTheory.EisensteinResidue
open import NumberTheory.EisensteinDescentSetup
open import NumberTheory.EisensteinCubeIdentities using (module Eisenstein)
open Eisenstein using (ω)

private
  3∣0 : + 3 S.∣ + 0
  3∣0 = S.divides (+ 0) refl

  -- x + k·3 ≡ 0 (mod 3) from x
  add-3k : ∀ {x} k → + 3 S.∣ x → + 3 S.∣ x + k * + 3
  add-3k k h = S.∣m∣n⇒∣m+n h (S.divides k refl)

  cube-factor : ∀ r → r * r * r - r ≡ ((r - + 1) * r) * (r - (- + 1))
  cube-factor = solve-∀

  cube-unit : ∀ c → c * c * c - c ≡ c * (c * c - + 1)
  cube-unit = solve-∀

  triple-factor : ∀ a c → a * ((a - c) * (a + c)) ≡ (a * a * a - a) - a * (c * c - + 1)
  triple-factor = solve-∀

------------------------------------------------------------------------
-- Integers

-- 3 ∤ r gives r ≡ 1 or r ≡ −1 (mod 3).
nonzero-mod3 : ∀ r → ¬ (+ 3 S.∣ r) → + 3 S.∣ r - + 1 ⊎ + 3 S.∣ r - (- + 1)
nonzero-mod3 r r≢0 = go (euclid3 ((r - + 1) * r) (r - (- + 1)) 3∣prod)
  where
  3∣prod : + 3 S.∣ ((r - + 1) * r) * (r - (- + 1))
  3∣prod = subst (+ 3 S.∣_) (cube-factor r) (three-cube r)
  go : + 3 S.∣ (r - + 1) * r ⊎ + 3 S.∣ r - (- + 1) → _
  go (inj₂ h) = inj₂ h
  go (inj₁ h) = go′ (euclid3 (r - + 1) r h)
    where go′ : + 3 S.∣ r - + 1 ⊎ + 3 S.∣ r → _
          go′ (inj₁ h′) = inj₁ h′
          go′ (inj₂ h′) = ⊥-elim (r≢0 h′)

-- 3 ∤ c gives 3 ∣ c² − 1.
square-one : ∀ c → ¬ (+ 3 S.∣ c) → + 3 S.∣ c * c - + 1
square-one c c≢0 = go (euclid3 c (c * c - + 1) (subst (+ 3 S.∣_) (cube-unit c) (three-cube c)))
  where
  go : + 3 S.∣ c ⊎ + 3 S.∣ c * c - + 1 → + 3 S.∣ c * c - + 1
  go (inj₁ h) = ⊥-elim (c≢0 h)
  go (inj₂ h) = h

-- 3 ∤ c gives 3 ∣ a, a − c or a + c.
three-ways : ∀ a c → ¬ (+ 3 S.∣ c) → + 3 S.∣ a ⊎ (+ 3 S.∣ a - c ⊎ + 3 S.∣ a + c)
three-ways a c c≢0 = go (euclid3 a ((a - c) * (a + c)) 3∣prod)
  where
  3∣prod : + 3 S.∣ a * ((a - c) * (a + c))
  3∣prod = subst (+ 3 S.∣_) (sym (triple-factor a c))
    (S.∣m∣n⇒∣m-n (three-cube a) (S.∣n⇒∣m*n a (square-one c c≢0)))
  go : + 3 S.∣ a ⊎ + 3 S.∣ (a - c) * (a + c) → _
  go (inj₁ h) = inj₁ h
  go (inj₂ h) = go′ (euclid3 (a - c) (a + c) h)
    where go′ : + 3 S.∣ a - c ⊎ + 3 S.∣ a + c → _
          go′ (inj₁ h′) = inj₂ (inj₁ h′)
          go′ (inj₂ h′) = inj₂ (inj₂ h′)

------------------------------------------------------------------------
-- ℤ[ω]

one′ minus-one′ : Q
one′ = + 1 +ω + 0
minus-one′ = - + 1 +ω + 0

-- λ ∤ t gives t³ ≡ ±1 (mod 3).
unit-residue : ∀ t → ¬ LamDivides t → Div3 (cb t ⊕ ⊖ one′) ⊎ Div3 (cb t ⊕ ⊖ minus-one′)
unit-residue t t≢0 = go (nonzero-mod3 (ρ t) (λ h → t≢0 (ρ⇒lam t h)))
  where
  go : + 3 S.∣ ρ t - + 1 ⊎ + 3 S.∣ ρ t - (- + 1) → _
  go (inj₁ h) = inj₁ (Div3-resp (+cr (⊖ one′) (cube≋cb t)) (cube-mod3 (+ 1) t h))
  go (inj₂ h) = inj₂ (Div3-resp (+cr (⊖ minus-one′) (cube≋cb t)) (cube-mod3 (- + 1) t h))

ρ-⊖ : ∀ t → ρ (⊖ t) ≡ - ρ t
ρ-⊖ (a +ω b) = sym (ℤP.neg-distrib-+ a b)

private
  recover : ∀ x w → x - (x + - w) ≡ w
  recover = solve-∀

  second : ∀ a c n → a - (+ 2 * c - (+ 1 * n) * + 3) ≡ (a + c) + (n - c) * + 3
  second = solve-∀

  ρ-diff : ∀ {p q y} → p ⊕ ⊖ q ≋ y → ρ p + - ρ q ≡ ρ y
  ρ-diff {p} {q} e = trans (sym (cong (λ w → ρ p + w) (ρ-⊖ q)))
    (trans (sym (ρ-⊕ p (⊖ q))) (ρ-cong e))

  from-diff : ∀ {x w c} → x + - w ≡ c → w ≡ x - c
  from-diff {x} {w} {c} e = trans (sym (recover x w)) (cong (λ v → x - v) e)

-- If q₀ − q₁ = y and q₀ − q₂ = (−ω²)y with λ ∤ y, then
-- ρ q₁ = ρ q₀ − ρ y and ρ q₂ = (ρ q₀ + ρ y) + (im y − ρ y)·3,
-- so `three-ways` shows that λ divides one of q₀, q₁, q₂.
one-of-three : ∀ {q₀ q₁ q₂ y} → q₀ ⊕ ⊖ q₁ ≋ y → q₀ ⊕ ⊖ q₂ ≋ ⊖ (ω ⊗ ω) ⊗ y →
               ¬ LamDivides y → LamDivides q₀ ⊎ (LamDivides q₁ ⊎ LamDivides q₂)
one-of-three {q₀} {q₁} {q₂} {y} e₁ e₂ y≢0 =
  go (three-ways (ρ q₀) (ρ y) (λ h → y≢0 (ρ⇒lam y h)))
  where
  a₁ : ρ q₁ ≡ ρ q₀ - ρ y
  a₁ = from-diff {ρ q₀} {ρ q₁} {ρ y} (ρ-diff {q₀} {q₁} {y} e₁)
  a₂ : ρ q₂ ≡ (ρ q₀ + ρ y) + (im y - ρ y) * + 3
  a₂ = trans (from-diff {ρ q₀} {ρ q₂} {+ 2 * ρ y - (+ 1 * im y) * + 3}
               (trans (ρ-diff {q₀} {q₂} {⊖ (ω ⊗ ω) ⊗ y} e₂) (ρ-⊗ (⊖ (ω ⊗ ω)) y)))
             (second (ρ q₀) (ρ y) (im y))
  go : + 3 S.∣ ρ q₀ ⊎ (+ 3 S.∣ ρ q₀ - ρ y ⊎ + 3 S.∣ ρ q₀ + ρ y) → _
  go (inj₁ h) = inj₁ (ρ⇒lam q₀ h)
  go (inj₂ (inj₁ h)) = inj₂ (inj₁ (ρ⇒lam q₁ (subst (+ 3 S.∣_) (sym a₁) h)))
  go (inj₂ (inj₂ h)) = inj₂ (inj₂ (ρ⇒lam q₂ (subst (+ 3 S.∣_) (sym a₂) (add-3k (im y - ρ y) h))))
