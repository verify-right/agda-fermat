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
-- `triple-factor` over ℤ are proved by explicit equational reasoning.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 17 (check exact section).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinDescentMod3 where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_)
import Data.Integer.Properties as ℤP
import Data.Integer.Divisibility.Signed as S
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as P
open P.≡-Reasoning
open import Relation.Nullary using (¬_)

open import NumberTheory.CubeAlgebra using (+-swap; cancel-mid; triple)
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

  -- (a + -X) + (X + c) = a + c
  cancel-mid′ : ∀ a X c → (a + - X) + (X + c) ≡ a + c
  cancel-mid′ a X c = trans (cong (λ w → (a + - X) + w) (ℤP.+-comm X c)) (cancel-mid a c X)

  -- -(x + -y) = -x + y
  neg-sub : ∀ x y → - (x + - y) ≡ - x + y
  neg-sub x y = trans (ℤP.neg-distrib-+ x (- y)) (cong (λ w → (- x) + w) (ℤP.neg-involutive y))

  -- (r - 1) r = r² - r
  pred-mul : ∀ r → (r - + 1) * r ≡ r * r + - r
  pred-mul r = trans (ℤP.*-distribʳ-+ r r (- + 1)) (cong (λ w → r * r + w) (ℤP.-1*i≡-i r))

  -- r³ - r = (r - 1) r (r + 1)
  cube-factor : ∀ r → r * r * r - r ≡ ((r - + 1) * r) * (r - (- + 1))
  cube-factor r = sym (begin
    ((r - + 1) * r) * (r - (- + 1))
      ≡⟨ cong (_* (r - (- + 1))) (pred-mul r) ⟩
    (r * r + - r) * (r + + 1)
      ≡⟨ ℤP.*-distribˡ-+ (r * r + - r) r (+ 1) ⟩
    (r * r + - r) * r + (r * r + - r) * + 1
      ≡⟨ cong₂ _+_ (ℤP.*-distribʳ-+ r (r * r) (- r)) (ℤP.*-identityʳ (r * r + - r)) ⟩
    (r * r * r + (- r) * r) + (r * r + - r)
      ≡⟨ cong (λ w → (r * r * r + w) + (r * r + - r)) (sym (ℤP.neg-distribˡ-* r r)) ⟩
    (r * r * r + - (r * r)) + (r * r + - r)
      ≡⟨ cancel-mid′ (r * r * r) (r * r) (- r) ⟩
    r * r * r + - r ∎)

  -- c³ - c = c (c² - 1)
  cube-unit : ∀ c → c * c * c - c ≡ c * (c * c - + 1)
  cube-unit c = sym (begin
    c * (c * c + - + 1)
      ≡⟨ ℤP.*-distribˡ-+ c (c * c) (- + 1) ⟩
    c * (c * c) + c * (- + 1)
      ≡⟨ cong₂ _+_ (sym (ℤP.*-assoc c c c)) (trans (sym (ℤP.neg-distribʳ-* c (+ 1))) (cong -_ (ℤP.*-identityʳ c))) ⟩
    c * c * c + - c ∎)

  -- a (a - c)(a + c) = (a³ - a) - a (c² - 1)
  triple-factor : ∀ a c → a * ((a - c) * (a + c)) ≡ (a * a * a - a) - a * (c * c - + 1)
  triple-factor a c = begin
    a * ((a - c) * (a + c))
      ≡⟨ cong (a *_) diff-sq ⟩
    a * (a * a + - (c * c))
      ≡⟨ ℤP.*-distribˡ-+ a (a * a) (- (c * c)) ⟩
    a * (a * a) + a * - (c * c)
      ≡⟨ cong₂ _+_ (sym (ℤP.*-assoc a a a)) (sym (ℤP.neg-distribʳ-* a (c * c))) ⟩
    a * a * a + - (a * (c * c))
      ≡⟨ sym (cancel-mid (a * a * a) (- (a * (c * c))) a) ⟩
    (a * a * a + - a) + (- (a * (c * c)) + a)
      ≡⟨ cong (λ w → (a * a * a + - a) + w) (sym (neg-sub (a * (c * c)) a)) ⟩
    (a * a * a - a) - (a * (c * c) + - a)
      ≡⟨ cong (λ w → (a * a * a - a) - w) (sym (trans (ℤP.*-distribˡ-+ a (c * c) (- + 1))
           (cong (λ w → a * (c * c) + w) (trans (sym (ℤP.neg-distribʳ-* a (+ 1))) (cong -_ (ℤP.*-identityʳ a)))))) ⟩
    (a * a * a - a) - a * (c * c - + 1) ∎
    where
    diff-sq : (a - c) * (a + c) ≡ a * a + - (c * c)
    diff-sq = begin
      (a + - c) * (a + c) ≡⟨ ℤP.*-distribˡ-+ (a + - c) a c ⟩
      (a + - c) * a + (a + - c) * c ≡⟨ cong₂ _+_ (ℤP.*-distribʳ-+ a a (- c)) (ℤP.*-distribʳ-+ c a (- c)) ⟩
      (a * a + (- c) * a) + (a * c + (- c) * c)
        ≡⟨ cong₂ _+_ (cong (λ w → a * a + w) (trans (sym (ℤP.neg-distribˡ-* c a)) (cong -_ (ℤP.*-comm c a))))
                      (cong (λ w → a * c + w) (sym (ℤP.neg-distribˡ-* c c))) ⟩
      (a * a + - (a * c)) + (a * c + - (c * c)) ≡⟨ cancel-mid′ (a * a) (a * c) (- (c * c)) ⟩
      a * a + - (c * c) ∎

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
  recover x w = begin
    x + - (x + - w)  ≡⟨ cong (λ w → x + w) (neg-sub x w) ⟩
    x + (- x + w)    ≡⟨ sym (ℤP.+-assoc x (- x) w) ⟩
    (x + - x) + w    ≡⟨ cong (_+ w) (ℤP.+-inverseʳ x) ⟩
    + 0 + w          ≡⟨ ℤP.+-identityˡ w ⟩
    w ∎

  second : ∀ a c n → a - (+ 2 * c - (+ 1 * n) * + 3) ≡ (a + c) + (n - c) * + 3
  second a c n = begin
    a + - (+ 2 * c + - ((+ 1 * n) * + 3))
      ≡⟨ cong (λ w → a + w) (neg-sub (+ 2 * c) ((+ 1 * n) * + 3)) ⟩
    a + (- (+ 2 * c) + (+ 1 * n) * + 3)
      ≡⟨ cong (λ w → a + w) (cong₂ _+_ (cong -_ (two-c c)) (cong (_* + 3) (ℤP.*-identityˡ n))) ⟩
    a + (- (c + c) + n * + 3)
      ≡⟨ core a c n ⟩
    (a + c) + (n * + 3 + - (c * + 3))
      ≡⟨ cong (λ w → (a + c) + w) (sym (trans (ℤP.*-distribʳ-+ (+ 3) n (- c)) (cong (λ w → n * + 3 + w) (sym (ℤP.neg-distribˡ-* c (+ 3)))))) ⟩
    (a + c) + (n - c) * + 3 ∎
    where
    two-c : ∀ c → + 2 * c ≡ c + c
    two-c c = trans (ℤP.*-distribʳ-+ c (+ 1) (+ 1)) (cong₂ _+_ (ℤP.*-identityˡ c) (ℤP.*-identityˡ c))
    core : ∀ a c n → a + (- (c + c) + n * + 3) ≡ (a + c) + (n * + 3 + - (c * + 3))
    core a c n = begin
      a + (- (c + c) + n3)  ≡⟨ cong (λ w → a + w) (sym step) ⟩
      a + (c + (n3 + - (c * + 3))) ≡⟨ sym (ℤP.+-assoc a c _) ⟩
      (a + c) + (n3 + - (c * + 3)) ∎
      where
      n3 = n * + 3
      step : c + (n3 + - (c * + 3)) ≡ - (c + c) + n3
      step = begin
        c + (n3 + - (c * + 3))  ≡⟨ cong (λ w → c + (n3 + - w)) (sym (triple c)) ⟩
        c + (n3 + - (c + (c + c))) ≡⟨ cong (λ w → c + (n3 + w)) (ℤP.neg-distrib-+ c (c + c)) ⟩
        c + (n3 + (- c + - (c + c))) ≡⟨ cong (λ w → c + w) (+-swap n3 (- c) (- (c + c))) ⟩
        c + (- c + (n3 + - (c + c))) ≡⟨ sym (ℤP.+-assoc c (- c) _) ⟩
        (c + - c) + (n3 + - (c + c)) ≡⟨ cong (λ w → w + (n3 + - (c + c))) (ℤP.+-inverseʳ c) ⟩
        + 0 + (n3 + - (c + c)) ≡⟨ ℤP.+-identityˡ _ ⟩
        n3 + - (c + c) ≡⟨ ℤP.+-comm n3 _ ⟩
        - (c + c) + n3 ∎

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
