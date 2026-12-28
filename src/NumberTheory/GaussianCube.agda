{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- A sum of two coprime squares that is an odd cube
--
-- `gaussian-cube`: if A² + B² = z³ with A, B coprime and z odd, then
--     A = a(a² − 3b²)  and  B = b(3a² − b²)
-- for integers a, b.
--
-- Proof.  In ℤ[i], α = A + Bi and its conjugate are coprime, because
-- α + ᾱ = 2A, α − ᾱ = 2Bi and αᾱ = z³ is odd.  Their product is z³, so
-- α = β³η with η a unit (`Algebra.CoprimePower.coprime-power`).  The units
-- ±1, ±i of ℤ[i] are cubes, hence α = (a + bi)³.
--
-- ℤ[i] is Euclidean by `NumberTheory.GaussianGCD`.
------------------------------------------------------------------------
module NumberTheory.GaussianCube where

open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.GaussianDivision using (module G)
open import NumberTheory.GaussianGCD using (size; size-zero; divide)
open import NumberTheory.CoprimeSquare using (unit-pm; sq-nat)
open import NumberTheory.PythagoreanTriple using (Odd)
open import NumberTheory.IntegerResidues
open G using (Q; _+√_; _≋_; _⊗_; zeroQ; quadraticRing)
import Algebra.CoprimePower quadraticRing as CG
import Algebra.EuclideanDomain quadraticRing as ED
open import Algebra.EuclideanBridge quadraticRing using (euclidean-from-size)

------------------------------------------------------------------------
-- ℤ[i]: cancellation, zero test, gcd

private
  norm-zero : ∀ x y → x * x + y * y ≡ + 0 → (x +√ y) ≋ zeroQ
  norm-zero x y e =
    squares-zero 0 1 0 x y (+ 0) (by1 (+ 1) e (solve (x ∷ y ∷ []))) ,
    squares-zero 0 1 0 y x (+ 0) (by1 (+ 1) e (solve (x ∷ y ∷ [])))

  cancelG : ∀ {g x y} → ¬ g ≋ zeroQ → g ⊗ x ≋ g ⊗ y → x ≋ y
  cancelG {p +√ q} {x₁ +√ x₂} {y₁ +√ y₂} g≢0 (e₁ , e₂) =
    cancelZ N≢0 (re-part e₁ e₂) , cancelZ N≢0 (im-part e₁ e₂)
    where
    N≢0 : ¬ (p * p + q * q ≡ + 0)
    N≢0 h = g≢0 (norm-zero p q h)
    re-part : p * x₁ + (- + 1) * (q * x₂) ≡ p * y₁ + (- + 1) * (q * y₂) → p * x₂ + q * x₁ ≡ p * y₂ + q * y₁ →
      (p * p + q * q) * x₁ ≡ (p * p + q * q) * y₁
    re-part h₁ h₂ = by2 p q h₁ h₂ (solve (p ∷ q ∷ x₁ ∷ x₂ ∷ y₁ ∷ y₂ ∷ []))
    im-part : p * x₁ + (- + 1) * (q * x₂) ≡ p * y₁ + (- + 1) * (q * y₂) → p * x₂ + q * x₁ ≡ p * y₂ + q * y₁ →
      (p * p + q * q) * x₂ ≡ (p * p + q * q) * y₂
    im-part h₁ h₂ = by2 (- q) p h₁ h₂ (solve (p ∷ q ∷ x₁ ∷ x₂ ∷ y₁ ∷ y₂ ∷ []))

  zero?G : ∀ x → Dec (x ≋ zeroQ)
  zero?G (x +√ y) = (x ZP.≟ + 0) ×? (y ZP.≟ + 0)

  size-cong : ∀ {x y} → x ≋ y → size x ≡ size y
  size-cong {_ +√ _} {_ +√ _} (refl , refl) = refl

  gcdG : ∀ a b → CG.GCD a b
  gcdG = ED.gcd-cert (euclidean-from-size size size-zero divide size-cong refl)

------------------------------------------------------------------------
-- Units

  one-zero : ∀ x y → x * x + y * y ≡ + 1 → (x ≡ + 0) ⊎ (y ≡ + 0)
  one-zero x y e = go ∣ x ∣ ∣ y ∣ refl refl (ZP.+-injective (trans (sym (cong₂ _+_ (sq-nat x) (sq-nat y))) e))
    where
    go : ∀ m n → ∣ x ∣ ≡ m → ∣ y ∣ ≡ n → m ℕ.* m ℕ.+ n ℕ.* n ≡ 1 → (x ≡ + 0) ⊎ (y ≡ + 0)
    go zero n hx hy _ = inj₁ (ZP.∣i∣≡0⇒i≡0 hx)
    go (suc m) zero hx hy _ = inj₂ (ZP.∣i∣≡0⇒i≡0 hy)
    go (suc m) (suc n) hx hy h = ⊥-elim (absurd (NP.m+n≡0⇒n≡0 (m ℕ.+ m ℕ.* suc m) (NP.suc-injective h)))
      where
      absurd : ¬ (suc n ℕ.* suc n ≡ 0)
      absurd ()

  square-one : ∀ x → x * x ≡ + 1 → (x ≡ + 1) ⊎ (x ≡ -[1+ 0 ])
  square-one x e = unit-pm x (record { inv = x ; inv-η = e })

  unit-norm : ∀ e f g h → e * g + (- + 1) * (f * h) ≡ + 1 → e * h + f * g ≡ + 0 → e * e + f * f ≡ + 1
  unit-norm e f g h p q = go (unit-pm (e * e + f * f) (record { inv = g * g + h * h ; inv-η = prod }))
    where
    prod : (e * e + f * f) * (g * g + h * h) ≡ + 1
    prod = by2 (e * g + (- + 1) * (f * h) + + 1) (e * h + f * g) p q (solve (e ∷ f ∷ g ∷ h ∷ []))
    go : (e * e + f * f ≡ + 1) ⊎ (e * e + f * f ≡ -[1+ 0 ]) → e * e + f * f ≡ + 1
    go (inj₁ s) = s
    go (inj₂ s) = ⊥-elim (1≢0 (squares-zero 0 1 1 (+ 1) e f (by1 (+ 1) s (solve (e ∷ f ∷ [])))))
      where
      1≢0 : ¬ (+ 1 ≡ + 0)
      1≢0 ()

  units : ∀ e f → e * e + f * f ≡ + 1 →
    ((e ≡ + 1) × (f ≡ + 0)) ⊎ ((e ≡ -[1+ 0 ]) × (f ≡ + 0)) ⊎
    ((e ≡ + 0) × (f ≡ + 1)) ⊎ ((e ≡ + 0) × (f ≡ -[1+ 0 ]))
  units e f h = go (one-zero e f h)
    where
    go : (e ≡ + 0) ⊎ (f ≡ + 0) → _
    go (inj₁ e0) = pick (square-one f (by2 (+ 1) (- e) h e0 (solve (e ∷ f ∷ []))))
      where
      pick : (f ≡ + 1) ⊎ (f ≡ -[1+ 0 ]) → _
      pick (inj₁ s) = inj₂ (inj₂ (inj₁ (e0 , s)))
      pick (inj₂ s) = inj₂ (inj₂ (inj₂ (e0 , s)))
    go (inj₂ f0) = pick (square-one e (by2 (+ 1) (- f) h f0 (solve (e ∷ f ∷ []))))
      where
      pick : (e ≡ + 1) ⊎ (e ≡ -[1+ 0 ]) → _
      pick (inj₁ s) = inj₁ (s , f0)
      pick (inj₂ s) = inj₂ (inj₁ (s , f0))

------------------------------------------------------------------------
-- The cube of a + bi, times e + fi, in coordinates

  cube-re : ∀ a b e f →
    let p₁ = a * + 1 + (- + 1) * (b * + 0) ; q₁ = a * + 0 + b * + 1
        p₂ = a * p₁ + (- + 1) * (b * q₁)   ; q₂ = a * q₁ + b * p₁
        p₃ = a * p₂ + (- + 1) * (b * q₂)   ; q₃ = a * q₂ + b * p₂
    in p₃ * e + (- + 1) * (q₃ * f) ≡
       a * (a * a + - (+ 3 * (b * b))) * e + - (b * (+ 3 * (a * a) + - (b * b)) * f)
  cube-re a b e f = solve (a ∷ b ∷ e ∷ f ∷ [])

  cube-im : ∀ a b e f →
    let p₁ = a * + 1 + (- + 1) * (b * + 0) ; q₁ = a * + 0 + b * + 1
        p₂ = a * p₁ + (- + 1) * (b * q₁)   ; q₂ = a * q₁ + b * p₁
        p₃ = a * p₂ + (- + 1) * (b * q₂)   ; q₃ = a * q₂ + b * p₂
    in p₃ * f + q₃ * e ≡
       a * (a * a + - (+ 3 * (b * b))) * f + b * (+ 3 * (a * a) + - (b * b)) * e
  cube-im a b e f = solve (a ∷ b ∷ e ∷ f ∷ [])

CubeParts : ℤ → ℤ → Set
CubeParts A B = Σ ℤ λ a → Σ ℤ λ b →
  (A ≡ a * (a * a + - (+ 3 * (b * b)))) × (B ≡ b * (+ 3 * (a * a) + - (b * b)))

private
  absorb : ∀ A B a b e f → e * e + f * f ≡ + 1 →
    A ≡ a * (a * a + - (+ 3 * (b * b))) * e + - (b * (+ 3 * (a * a) + - (b * b)) * f) →
    B ≡ a * (a * a + - (+ 3 * (b * b))) * f + b * (+ 3 * (a * a) + - (b * b)) * e →
    CubeParts A B
  absorb A B a b e f n hA hB = go (units e f n)
    where
    go : _ → CubeParts A B
    go (inj₁ (refl , refl)) = a , b , trans hA (solve (a ∷ b ∷ [])) , trans hB (solve (a ∷ b ∷ []))
    go (inj₂ (inj₁ (refl , refl))) = - a , - b , trans hA (solve (a ∷ b ∷ [])) , trans hB (solve (a ∷ b ∷ []))
    go (inj₂ (inj₂ (inj₁ (refl , refl)))) = b , - a , trans hA (solve (a ∷ b ∷ [])) , trans hB (solve (a ∷ b ∷ []))
    go (inj₂ (inj₂ (inj₂ (refl , refl)))) = - b , a , trans hA (solve (a ∷ b ∷ [])) , trans hB (solve (a ∷ b ∷ []))

------------------------------------------------------------------------
-- The theorem

  coprime-conjugates : ∀ A B k s t → s * A + t * B ≡ + 1 → A * A + B * B ≡ + 2 * k + + 1 →
    CG.Coprime (A +√ B) (A +√ (- B))
  coprime-conjugates A B k s t c n =
    (A + - (k * s)) +√ (k * t + - B) , (- (k * s)) +√ (- (k * t)) , re-part , im-part
    where
    re-part : ((A + - (k * s)) * A + (- + 1) * ((k * t + - B) * B)) +
              ((- (k * s)) * A + (- + 1) * ((- (k * t)) * - B)) ≡ + 1
    re-part = by2 (- (+ 2 * k)) (+ 1) c n (solve (A ∷ B ∷ k ∷ s ∷ t ∷ []))
    im-part : ((A + - (k * s)) * B + (k * t + - B) * A) + ((- (k * s)) * - B + (- (k * t)) * A) ≡ + 0
    im-part = solve (A ∷ B ∷ k ∷ s ∷ t ∷ [])

  conjugate-product : ∀ A B z → A * A + B * B ≡ z * (z * z) →
    (A +√ B) ⊗ (A +√ (- B)) ≋ CG.pow (z +√ (+ 0)) 3
  conjugate-product A B z e = re-part , im-part
    where
    re-part : let p₁ = z * + 1 + (- + 1) * (+ 0 * + 0) ; q₁ = z * + 0 + + 0 * + 1
                  p₂ = z * p₁ + (- + 1) * (+ 0 * q₁)   ; q₂ = z * q₁ + + 0 * p₁
              in A * A + (- + 1) * (B * - B) ≡ z * p₂ + (- + 1) * (+ 0 * q₂)
    re-part = by1 (+ 1) e (solve (A ∷ B ∷ z ∷ []))
    im-part : let p₁ = z * + 1 + (- + 1) * (+ 0 * + 0) ; q₁ = z * + 0 + + 0 * + 1
                  p₂ = z * p₁ + (- + 1) * (+ 0 * q₁)   ; q₂ = z * q₁ + + 0 * p₁
              in A * - B + B * A ≡ z * q₂ + + 0 * p₂
    im-part = solve (A ∷ B ∷ z ∷ [])

gaussian-cube : ∀ A B z → CP.Coprime A B → Odd z → A * A + B * B ≡ z * (z * z) → CubeParts A B
gaussian-cube A B z (s , t , c) (j , hj) e =
  go (CG.coprime-power zero?G cancelG gcdG (A +√ B) (A +√ (- B)) (z +√ (+ 0)) 2
       (coprime-conjugates A B k s t (bezout-eq s t A B c) odd-norm) (conjugate-product A B z e))
  where
  k = + 4 * (j * j * j) + + 6 * (j * j) + + 3 * j
  odd-norm : A * A + B * B ≡ + 2 * k + + 1
  odd-norm = by2 {B = + 2 * (+ 4 * (j * j * j) + + 6 * (j * j) + + 3 * j) + + 1}
    (+ 1) (z * z + z * (+ 2 * j + + 1) + (+ 2 * j + + 1) * (+ 2 * j + + 1)) e hj (solve (A ∷ B ∷ z ∷ j ∷ []))
  go : (Σ Q λ d → Σ Q λ η → CG.Unit η × ((A +√ B) ≋ CG.pow d 3 ⊗ η)) → CubeParts A B
  go (a +√ b , e′ +√ f , record { inv = g +√ h ; inv-η = u₁ , u₂ } , hA , hB) =
    absorb A B a b e′ f (unit-norm e′ f g h u₁ u₂) (trans hA (cube-re a b e′ f)) (trans hB (cube-im a b e′ f))
