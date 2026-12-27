------------------------------------------------------------------------
-- Residues of ℤ[ω] modulo λ = 1 − ω
--
-- ω² = −1 − ω.  Put ρ(a + bω) = a + b ∈ ℤ.  Because λ = 1 − ω has norm 3
-- and ω ≡ 1 (mod λ), ρ reduces an Eisenstein integer modulo λ, with
-- values in ℤ/3:
--
--   * `ρ-⊕`, `ρ-⊗`: ρ(x + y) = ρx + ρy and
--       ρ(xy) = ρx · ρy − 3·(im x · im y), so ρ is a ring homomorphism
--       ℤ[ω] → ℤ/3 (`ρ-⊕`, `ρ-⊗`, `ρ-cong`);
--   * `ρ⇒lam`, `lam⇒ρ`: λ ∣ t  exactly when  3 ∣ ρ(t);
--   * `lam-prime`: λ ∣ s·t implies λ ∣ s or λ ∣ t (Euclid's lemma for
--       3 in ℤ, transported along ρ);
--   * `cube-re`, `cube-im`: t³ = ρ(t)³ − 3(a²b + 2ab²) + 3ab(a − b)·ω for
--       t = a + bω.  Hence t³ ≡ ρ(t)³ (mod 3) coordinatewise;
--   * `ρ-cube`: ρ(t³) ≡ ρ(t) (mod 3), since 3 ∣ r³ − r (`three-cube`);
--   * `cube-mod3`: if ρ(t) ≡ ε (mod 3) then t³ ≡ ε (mod 3).  For ε = ±1
--       this is the congruence t³ ≡ ±1 (mod 3) of the Eisenstein descent
--       for x³ + y³ = z³; `cube-lam`: λ ∣ t gives 3 ∣ t³.
--
-- "Mod 3" in ℤ[ω] means both coordinates are divisible by 3 (`Div3`).
-- All statements are proved constructively.  The coordinate identities
-- are ring identities in ℤ, proved by the integer ring solver.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 14 and Chapter 17 (the case n = 3
-- of Fermat's last theorem; check the exact section).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinResidue where

open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_; ∣_∣)
import Data.Integer.Properties as ℤP
import Data.Integer.DivMod as ℤD
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Integer.Divisibility.Signed as S
import Data.Nat.Base as ℕ
import Data.Nat.Divisibility as ℕD
import Data.Nat.Primality as ℕPr
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
import Relation.Nullary.Decidable as Dec

open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; re; im; _⊗_; _⊕_; ⊖_)

------------------------------------------------------------------------
-- The residue map

ρ : Q → ℤ
ρ x = re x + im x

-- 3 divides both coordinates.
Div3 : Q → Set
Div3 x = (+ 3 S.∣ re x) × (+ 3 S.∣ im x)

-- λ = 1 − ω
lam : Q
lam = + 1 +ω (- + 1)

-- t ↦ t³, written as in the descent: x ⊗ x ⊗ x = (x ⊗ x) ⊗ x.
cube : Q → Q
cube t = t ⊗ t ⊗ t

LamDivides : Q → Set
LamDivides t = Σ Q λ q → (q ⊗ lam) E.≋ t

------------------------------------------------------------------------
-- ρ is a ring homomorphism to ℤ/3

ρ-cong : ∀ {x y} → x E.≋ y → ρ x ≡ ρ y
ρ-cong (p , q) = cong₂ _+_ p q

ρ-⊕ : ∀ x y → ρ (x ⊕ y) ≡ ρ x + ρ y
ρ-⊕ (a +ω b) (a′ +ω b′) = law a b a′ b′
  where
  law : ∀ a b a′ b′ → (a + a′) + (b + b′) ≡ (a + b) + (a′ + b′)
  law = solve-∀

ρ-⊗ : ∀ x y → ρ (x ⊗ y) ≡ ρ x * ρ y - (im x * im y) * + 3
ρ-⊗ (a +ω b) (a′ +ω b′) = law a b a′ b′
  where
  law : ∀ a b a′ b′ →
    (a * a′ - + 1 * (b * b′)) + (a * b′ + b * a′ + (- + 1) * (b * b′))
      ≡ (a + b) * (a′ + b′) - (b * b′) * + 3
  law = solve-∀

ρ-lam : ρ lam ≡ + 0
ρ-lam = refl

------------------------------------------------------------------------
-- λ ∣ t  ⇔  3 ∣ ρ t

private
  re-law : ∀ a k → (a - k) * + 1 - + 1 * (k * (- + 1)) ≡ a
  re-law = solve-∀

  im-law : ∀ a k → (a - k) * (- + 1) + k * + 1 + (- + 1) * (k * (- + 1)) ≡ k * + 3 - a
  im-law = solve-∀

  telescope : ∀ a b → a + b - a ≡ b
  telescope = solve-∀

  quotient-law : ∀ d → + 0 - (d * (- + 1)) * + 3 ≡ d * + 3
  quotient-law = solve-∀

ρ⇒lam : ∀ t → + 3 S.∣ ρ t → LamDivides t
ρ⇒lam (a +ω b) (S.divides k eq) =
  ((a - k) +ω k) , re-law a k ,
  trans (im-law a k) (trans (cong (_- a) (sym eq)) (telescope a b))

lam⇒ρ : ∀ t → LamDivides t → + 3 S.∣ ρ t
lam⇒ρ t (q , e) = S.divides (im q) (trans (sym (ρ-cong e)) (trans (ρ-⊗ q lam)
  (trans (cong (λ z → z - (im q * (- + 1)) * + 3) (ℤP.*-zeroʳ (ρ q))) (quotient-law (im q)))))

------------------------------------------------------------------------
-- λ is prime

private
  -- 3 ∣ x − y·3 implies 3 ∣ x.
  add-multiple : ∀ x y → + 3 S.∣ x - y * + 3 → + 3 S.∣ x
  add-multiple x y (S.divides q eq) = S.divides (q + y)
    (trans (law x y) (trans (cong (_+ y * + 3) eq) (sym (ℤP.*-distribʳ-+ (+ 3) q y))))
    where
    law : ∀ x y → x ≡ (x - y * + 3) + y * + 3
    law = solve-∀

  prime3 : ℕPr.Prime 3
  prime3 = Dec.from-yes (ℕPr.prime? 3)

-- Euclid's lemma for 3 in ℤ, from the one in ℕ.
euclid3 : ∀ x y → + 3 S.∣ x * y → + 3 S.∣ x ⊎ + 3 S.∣ y
euclid3 x y h = Sum.map (S.∣ᵤ⇒∣ {+ 3} {x}) (S.∣ᵤ⇒∣ {+ 3} {y})
  (ℕPr.euclidsLemma ∣ x ∣ ∣ y ∣ prime3 (subst (3 ℕD.∣_) (ℤP.abs-* x y) (S.∣⇒∣ᵤ h)))

lam-prime : ∀ s t → LamDivides (s ⊗ t) → LamDivides s ⊎ LamDivides t
lam-prime s t d = Sum.map (ρ⇒lam s) (ρ⇒lam t)
  (euclid3 (ρ s) (ρ t) (add-multiple (ρ s * ρ t) (im s * im t)
    (subst (+ 3 S.∣_) (ρ-⊗ s t) (lam⇒ρ (s ⊗ t) d))))

------------------------------------------------------------------------
-- Cubes

private
  cube-re-law : ∀ a b →
    (a * a - + 1 * (b * b)) * a - + 1 * ((a * b + b * a + (- + 1) * (b * b)) * b)
      - (a + b) * (a + b) * (a + b)
    ≡ (- (a * a * b + + 2 * (a * b * b))) * + 3
  cube-re-law = solve-∀

  cube-im-law : ∀ a b →
    (a * a - + 1 * (b * b)) * b + (a * b + b * a + (- + 1) * (b * b)) * a
      + (- + 1) * ((a * b + b * a + (- + 1) * (b * b)) * b)
    ≡ (a * b * (a - b)) * + 3
  cube-im-law = solve-∀

-- t³ = ρ(t)³ − 3(a²b + 2ab²) + 3ab(a − b) ω   for t = a + bω.
cube-re : ∀ t → re (cube t) - ρ t * ρ t * ρ t ≡ (- (re t * re t * im t + + 2 * (re t * im t * im t))) * + 3
cube-re (a +ω b) = cube-re-law a b

cube-im : ∀ t → im (cube t) ≡ (re t * im t * (re t - im t)) * + 3
cube-im (a +ω b) = cube-im-law a b

private
  cube-re-div : ∀ t → + 3 S.∣ re (cube t) - ρ t * ρ t * ρ t
  cube-re-div t = S.divides (- (re t * re t * im t + + 2 * (re t * im t * im t))) (cube-re t)

  cube-im-div : ∀ t → + 3 S.∣ im (cube t)
  cube-im-div t = S.divides (re t * im t * (re t - im t)) (cube-im t)

-- 3 ∣ r³ − r.  Write r = s + 3q with s ∈ {0, 1, 2}; in each case r³ − r = 3·(…).
three-cube : ∀ r → + 3 S.∣ r * r * r - r
three-cube r = go (r ℤ.%ℕ 3) (r ℤ./ℕ 3) (ℤD.a≡a%ℕn+[a/ℕn]*n r 3) (ℤD.n%ℕd<d r 3)
  where
  law₀ : ∀ q → (+ 0 + q * + 3) * (+ 0 + q * + 3) * (+ 0 + q * + 3) - (+ 0 + q * + 3)
              ≡ (q * q * q * + 9 - q) * + 3
  law₀ = solve-∀
  law₁ : ∀ q → (+ 1 + q * + 3) * (+ 1 + q * + 3) * (+ 1 + q * + 3) - (+ 1 + q * + 3)
              ≡ (+ 2 * q + + 9 * (q * q) + + 9 * (q * q * q)) * + 3
  law₁ = solve-∀
  law₂ : ∀ q → (+ 2 + q * + 3) * (+ 2 + q * + 3) * (+ 2 + q * + 3) - (+ 2 + q * + 3)
              ≡ (+ 2 + + 11 * q + + 18 * (q * q) + + 9 * (q * q * q)) * + 3
  law₂ = solve-∀

  go : ∀ m q → r ≡ + m + q * + 3 → m ℕ.< 3 → + 3 S.∣ r * r * r - r
  go ℕ.zero q eq _ = S.divides (q * q * q * + 9 - q) (trans (cong (λ z → z * z * z - z) eq) (law₀ q))
  go (ℕ.suc ℕ.zero) q eq _ = S.divides (+ 2 * q + + 9 * (q * q) + + 9 * (q * q * q)) (trans (cong (λ z → z * z * z - z) eq) (law₁ q))
  go (ℕ.suc (ℕ.suc ℕ.zero)) q eq _ = S.divides (+ 2 + + 11 * q + + 18 * (q * q) + + 9 * (q * q * q)) (trans (cong (λ z → z * z * z - z) eq) (law₂ q))
  go (ℕ.suc (ℕ.suc (ℕ.suc _))) _ _ (ℕ.s≤s (ℕ.s≤s (ℕ.s≤s ())))

private
  sum-law : ∀ c i r → (c - r * r * r + i) + (r * r * r - r) ≡ (c + i) - r
  sum-law = solve-∀

  split-law : ∀ c r ε → (c - r * r * r) + (r * r * r - r) + (r - ε) ≡ c + - ε
  split-law = solve-∀

-- ρ(t³) ≡ ρ(t) (mod 3).
ρ-cube : ∀ t → + 3 S.∣ ρ (cube t) - ρ t
ρ-cube t = subst (+ 3 S.∣_) (sum-law (re (cube t)) (im (cube t)) (ρ t))
  (S.∣m∣n⇒∣m+n
    (S.∣m∣n⇒∣m+n (cube-re-div t) (cube-im-div t))
    (three-cube (ρ t)))

-- If ρ(t) ≡ ε (mod 3) then t³ ≡ ε (mod 3).
cube-mod3 : ∀ ε t → + 3 S.∣ ρ t - ε → Div3 (cube t ⊕ ⊖ (ε +ω + 0))
cube-mod3 ε t h =
  subst (+ 3 S.∣_) (split-law (re (cube t)) (ρ t) ε)
    (S.∣m∣n⇒∣m+n (S.∣m∣n⇒∣m+n (cube-re-div t) (three-cube (ρ t))) h) ,
  subst (+ 3 S.∣_) (sym (ℤP.+-identityʳ (im (cube t)))) (cube-im-div t)

-- λ ∣ t implies 3 ∣ t³.
cube-lam : ∀ t → LamDivides t → Div3 (cube t)
cube-lam t d with cube-mod3 (+ 0) t (subst (+ 3 S.∣_) (sym (ℤP.+-identityʳ (ρ t))) (lam⇒ρ t d))
... | h₁ , h₂ = subst (+ 3 S.∣_) (ℤP.+-identityʳ (re (cube t))) h₁ ,
                 subst (+ 3 S.∣_) (ℤP.+-identityʳ (im (cube t))) h₂
