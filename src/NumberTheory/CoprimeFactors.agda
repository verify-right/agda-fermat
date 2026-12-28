{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Coprime factors of fourth and eighth powers in ℤ
--
--   `coprime-factors`: divisors of coprime integers are coprime.
--   `coprime-sum-product`: a + b coprime to ab gives a coprime to b.
--   `coprime-shift`: a coprime to c gives a coprime to c + ka.
--   `fourth-powers`: coprime a, b with ab = c⁴, c ≠ 0, are p⁴, q⁴ or
--       −p⁴, −q⁴, and p⁴q⁴ = c⁴.
--   `three-fourth-powers`: coprime a, b with ab = 3c⁴, c ≠ 0: one factor
--       is 3s⁴ and the other r⁴, up to a common sign.
--   `cubes`: coprime factors of a cube are cubes.
--   `eighth-power`: a coprime to b and ab = ±c⁸ give a = ±d⁸.
--
-- The powers come from `Algebra.CoprimePower.coprime-power`: a coprime
-- factor of an n-th power is an n-th power times a unit, and the units of
-- ℤ are ±1.
------------------------------------------------------------------------
module NumberTheory.CoprimeFactors where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.CoprimePowerInteger using (gcdZ; cancelZ; integer-coprime-odd-power)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.CoprimeSquare using (unit-pm)
open import NumberTheory.IntegerResidues

------------------------------------------------------------------------
-- Coprimality

coprime-factors : ∀ {x y a b} k l → x ≡ a * k → y ≡ b * l → Coprime x y → Coprime a b
coprime-factors {x} {y} {a} {b} k l ex ey (s , t , e) = bezout (s * k) (t * l) a b
  (by3 (+ 1) (- s) (- t) (bezout-eq s t x y e) ex ey (solve (x ∷ y ∷ a ∷ b ∷ k ∷ l ∷ s ∷ t ∷ [])))

coprime-sum-product : ∀ {a b} → Coprime (a + b) (a * b) → Coprime a b
coprime-sum-product {a} {b} (s , t , e) = bezout (s + t * b) s a b
  (by1 (+ 1) (bezout-eq s t (a + b) (a * b) e) (solve (a ∷ b ∷ s ∷ t ∷ [])))

coprime-shift : ∀ {a b} c k → b ≡ c + k * a → Coprime a c → Coprime a b
coprime-shift {a} {b} c k h (s , t , e) = bezout (s + - (t * k)) t a b
  (by2 (+ 1) t (bezout-eq s t a c e) h (solve (a ∷ b ∷ c ∷ k ∷ s ∷ t ∷ [])))

coprime-swap : ∀ {a b} → Coprime a b → Coprime b a
coprime-swap {a} {b} = CP.coprime-sym {a} {b}

coprime-times : ∀ {a b c} → Coprime a b → Coprime a c → Coprime a (b * c)
coprime-times {a} {b} {c} = CP.coprime-* {a} {b} {c}

-- a coprime factor m of ab divides b
gauss : ∀ a b m c → Coprime a m → a * b ≡ m * c → Σ ℤ λ q → b ≡ m * q
gauss a b m c (s , t , e) h = s * c + t * b ,
  by2 (- b) s (bezout-eq s t a m e) h (solve (a ∷ b ∷ m ∷ c ∷ s ∷ t ∷ []))

coprime-neg : ∀ {u v} → Coprime u v → Coprime (- u) v
coprime-neg {u} {v} (s , t , e) = bezout (- s) t (- u) v
  (by1 (+ 1) (bezout-eq s t u v e) (solve (u ∷ v ∷ s ∷ t ∷ [])))

square-coprime : ∀ {a b} → Coprime a b → Coprime (a * a) (b * b)
square-coprime {a} {b} c = coprime-swap {b * b} {a * a} (coprime-times {b * b} {a} {a} b²⊥a b²⊥a)
  where
  b²⊥a : Coprime (b * b) a
  b²⊥a = coprime-swap {a} {b * b} (coprime-times {a} {b} {b} c c)

------------------------------------------------------------------------
-- Coprime factors of a cube are cubes

CubeOf : ℤ → Set
CubeOf a = Σ ℤ λ d → a ≡ d * (d * d)

cubes : ∀ a b c → Coprime a b → a * b ≡ c * (c * c) → CubeOf a × CubeOf b
cubes a b c cop e = go (integer-coprime-odd-power a b c 1 cop (trans e (sym (pow3 c))))
  where
  pow3 : ∀ x → CP.pow x 3 ≡ x * (x * x)
  pow3 x = cong (λ w → x * (x * w)) (ZP.*-identityʳ x)
  go : (Σ ℤ λ d → a ≡ CP.pow d 3) × (Σ ℤ λ d → b ≡ CP.pow d 3) → CubeOf a × CubeOf b
  go ((d , p) , (f , q)) = (d , trans p (pow3 d)) , (f , trans q (pow3 f))

------------------------------------------------------------------------
-- Factors of a power

private
  signed : ∀ p η → (η ≡ + 1) ⊎ (η ≡ -[1+ 0 ]) → (p * η ≡ p) ⊎ (p * η ≡ - p)
  signed p η (inj₁ e) = inj₁ (by1 p e (solve (p ∷ η ∷ [])))
  signed p η (inj₂ e) = inj₂ (by1 p e (solve (p ∷ η ∷ [])))

signed-power : ∀ n {a b c} → Coprime a b → a * b ≡ CP.pow c (suc n) →
  Σ ℤ λ d → (a ≡ CP.pow d (suc n)) ⊎ (a ≡ - CP.pow d (suc n))
signed-power n {a} {b} {c} cop e =
  go (CP.coprime-power (λ x → x ZP.≟ + 0) cancelZ gcdZ a b c n cop e)
  where
  go : (Σ ℤ λ d → Σ ℤ λ η → CP.Unit η × (a ≡ CP.pow d (suc n) * η)) →
       Σ ℤ λ d → (a ≡ CP.pow d (suc n)) ⊎ (a ≡ - CP.pow d (suc n))
  go (d , η , u , h) = d , sign (signed (CP.pow d (suc n)) η (unit-pm η u))
    where
    P = CP.pow d (suc n)
    sign : (P * η ≡ P) ⊎ (P * η ≡ - P) → (a ≡ P) ⊎ (a ≡ - P)
    sign (inj₁ f) = inj₁ (trans h f)
    sign (inj₂ f) = inj₂ (trans h f)

private
  pow4 : ∀ x → CP.pow x 4 ≡ x * x * (x * x)
  pow4 x = trans (cong (λ w → x * (x * (x * w))) (ZP.*-identityʳ x)) (solve (x ∷ []))

  pow8 : ∀ x → CP.pow x 8 ≡ x * x * (x * x) * (x * x * (x * x))
  pow8 x = trans (cong (λ w → x * (x * (x * (x * (x * (x * (x * w))))))) (ZP.*-identityʳ x)) (solve (x ∷ []))

  replace : ∀ {a P Q : ℤ} → P ≡ Q → (a ≡ P) ⊎ (a ≡ - P) → (a ≡ Q) ⊎ (a ≡ - Q)
  replace e (inj₁ h) = inj₁ (trans h e)
  replace e (inj₂ h) = inj₂ (trans h (cong -_ e))

fourth-power : ∀ {a b c} → Coprime a b → a * b ≡ c * c * (c * c) →
  Σ ℤ λ d → (a ≡ d * d * (d * d)) ⊎ (a ≡ - (d * d * (d * d)))
fourth-power {a} {b} {c} cop e = go (signed-power 3 {a} {b} {c} cop (trans e (sym (pow4 c))))
  where
  go : (Σ ℤ λ d → (a ≡ CP.pow d 4) ⊎ (a ≡ - CP.pow d 4)) → Σ ℤ λ d → (a ≡ d * d * (d * d)) ⊎ (a ≡ - (d * d * (d * d)))
  go (d , h) = d , replace (pow4 d) h

eighth-power : ∀ {a b c} → Coprime a b →
  (a * b ≡ c * c * (c * c) * (c * c * (c * c))) ⊎ (a * b ≡ - (c * c * (c * c) * (c * c * (c * c)))) →
  Σ ℤ λ d → (a ≡ d * d * (d * d) * (d * d * (d * d))) ⊎ (a ≡ - (d * d * (d * d) * (d * d * (d * d))))
eighth-power {a} {b} {c} cop = λ where
    (inj₁ e) → go (signed-power 7 {a} {b} {c} cop (trans e (sym (pow8 c))))
    (inj₂ e) → go (signed-power 7 {a} {b = - b} {c} (flip cop) (trans (neg (c * c * (c * c) * (c * c * (c * c))) e) (sym (pow8 c))))
  where
  go : (Σ ℤ λ d → (a ≡ CP.pow d 8) ⊎ (a ≡ - CP.pow d 8)) →
       Σ ℤ λ d → (a ≡ d * d * (d * d) * (d * d * (d * d))) ⊎ (a ≡ - (d * d * (d * d) * (d * d * (d * d))))
  go (d , h) = d , replace (pow8 d) h
  flip : Coprime a b → Coprime a (- b)
  flip (s , t , e) = bezout s (- t) a (- b) (by1 (+ 1) (bezout-eq s t a b e) (solve (a ∷ b ∷ s ∷ t ∷ [])))
  neg : ∀ p → a * b ≡ - p → a * - b ≡ p
  neg p e = by1 -[1+ 0 ] e (solve (a ∷ b ∷ p ∷ []))

------------------------------------------------------------------------
-- Two coprime factors of a nonzero fourth power have the same sign

SameSign : ℤ → ℤ → ℤ → ℤ → Set
SameSign a b x y = ((a ≡ x) × (b ≡ y)) ⊎ ((a ≡ - x) × (b ≡ - y))

FourthPowers : ℤ → ℤ → ℤ → Set
FourthPowers a b c = Σ ℤ λ p → Σ ℤ λ q →
  SameSign a b (p * p * (p * p)) (q * q * (q * q)) ×
  ((p * p * (p * p)) * (q * q * (q * q)) ≡ c * c * (c * c))

private
  signs-nn : ∀ P Q → P * Q ≡ - P * - Q
  signs-nn P Q = solve (P ∷ Q ∷ [])

  signs-pn : ∀ P Q → - (P * Q) ≡ P * - Q
  signs-pn P Q = solve (P ∷ Q ∷ [])

  signs-np : ∀ P Q → - (P * Q) ≡ - P * Q
  signs-np P Q = solve (P ∷ Q ∷ [])

fourth-powers : ∀ {a b c} → c ≢ + 0 → Coprime a b → a * b ≡ c * c * (c * c) → FourthPowers a b c
fourth-powers {a} {b} {c} c≢0 cop e =
  go (fourth-power {a} {b} {c} cop e)
     (fourth-power {b} {a} {c} (coprime-swap {a} {b} cop) (trans (ZP.*-comm b a) e))
  where
  Pw : ℤ → ℤ → Set
  Pw a d = (a ≡ d * d * (d * d)) ⊎ (a ≡ - (d * d * (d * d)))
  -- opposite signs: (p²q²)² + (c²)² = 0
  opposite : ∀ p q → - ((p * p * (p * p)) * (q * q * (q * q))) ≡ c * c * (c * c) → ⊥
  opposite p q h = c≢0 (square-zero c²≡0)
    where
    c²≡0 : c * c ≡ + 0
    c²≡0 = squares-zero 0 1 0 (c * c) (p * p * (q * q)) (+ 0) (by1 -[1+ 0 ] h (solve (p ∷ q ∷ c ∷ [])))
  go : (Σ ℤ (Pw a)) → (Σ ℤ (Pw b)) → FourthPowers a b c
  go (p , inj₁ ha) (q , inj₁ hb) = p , q , inj₁ (ha , hb) , trans (sym (cong₂ _*_ ha hb)) e
  go (p , inj₂ ha) (q , inj₂ hb) = p , q , inj₂ (ha , hb) ,
    trans (signs-nn (p * p * (p * p)) (q * q * (q * q))) (trans (sym (cong₂ _*_ ha hb)) e)
  go (p , inj₁ ha) (q , inj₂ hb) = ⊥-elim (opposite p q
    (trans (signs-pn (p * p * (p * p)) (q * q * (q * q))) (trans (sym (cong₂ _*_ ha hb)) e)))
  go (p , inj₂ ha) (q , inj₁ hb) = ⊥-elim (opposite p q
    (trans (signs-np (p * p * (p * p)) (q * q * (q * q))) (trans (sym (cong₂ _*_ ha hb)) e)))

------------------------------------------------------------------------
-- ab = 3c⁴

ThreeFourthPowers : ℤ → ℤ → ℤ → Set
ThreeFourthPowers a b c = Σ ℤ λ r → Σ ℤ λ s →
  SameSign a b (r * r * (r * r)) (+ 3 * (s * s * (s * s))) ×
  ((r * r * (r * r)) * (s * s * (s * s)) ≡ c * c * (c * c))

three-fourth-powers : ∀ {a b c} → c ≢ + 0 → Coprime a b → a * b ≡ + 3 * (c * c * (c * c)) →
  ThreeFourthPowers a b c ⊎ ThreeFourthPowers b a c
three-fourth-powers {a} {b} {c} c≢0 cop e = go (euclid-three {a} {b} (c * c * (c * c)) e)
  where
  half : ∀ {a b} → Coprime a b → a * b ≡ + 3 * (c * c * (c * c)) → Multiple3 b → ThreeFourthPowers a b c
  half {a} {b} cop e (m , h) = finish (fourth-powers {a} {m} {c} c≢0
      (coprime-factors {a} {b} {a} {m} (+ 1) (+ 3) (sym (ZP.*-identityʳ a)) (trans h (ZP.*-comm (+ 3) m)) cop)
      (cancelZ {+ 3} (λ ()) (by2 (+ 1) (- a) e h (solve (a ∷ b ∷ c ∷ m ∷ [])))))
    where
    finish : FourthPowers a m c → ThreeFourthPowers a b c
    finish (r , s , inj₁ (ha , hm) , p) = r , s , inj₁ (ha , trans h (cong (+ 3 *_) hm)) , p
    finish (r , s , inj₂ (ha , hm) , p) = r , s , inj₂ (ha , trans h (trans (cong (+ 3 *_) hm) (sym (ZP.neg-distribʳ-* (+ 3) (s * s * (s * s)))))) , p
  go : Multiple3 a ⊎ Multiple3 b → ThreeFourthPowers a b c ⊎ ThreeFourthPowers b a c
  go (inj₂ h) = inj₁ (half {a} {b} cop e h)
  go (inj₁ h) = inj₂ (half {b} {a} (coprime-swap {a} {b} cop) (trans (ZP.*-comm b a) e) h)
