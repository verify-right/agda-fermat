{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- x⁴ + y⁴ = z³ has no solution in coprime nonzero integers
--
-- Theorem `no-fourth-fourth-cube`.  Proof.
--
--  1. (`odd-cube`) Modulo 8, z is odd.
--  2. By `gaussian-cube`, x² = a(a² − 3b²) and y² = b(3a² − b²), with a, b
--     coprime and nonzero.
--  3. (`cofactor`) If 3 ∤ a, a square equal to c(a² − 3m) with coprime
--     factors makes a² − 3m a square; the sign is fixed modulo 3.
--  4. If 3 divides neither a nor b, then a² = 3b² + q² and b² = 3a² + s²,
--     so 8a² + 3s² + q² = 0 and a = 0.
--  5. (`three-divides`) If b = 3c, then y = 3w and w² = c(a² − 3c²).  Hence
--     a = ±p², c = ±v² and p⁴ = 3v⁴ + q², against
--     `QuarticThreeDescent.no-solution`.  The case 3 ∣ a follows by
--     exchanging x and y.
------------------------------------------------------------------------
module NumberTheory.FourthFourthCube where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.CoprimeSquare using (coprime-square)
open import NumberTheory.IntegerResidues
open import NumberTheory.CoprimeFactors
open import NumberTheory.GaussianCube using (CubeParts; gaussian-cube)
open import NumberTheory.QuarticThreeDescent using (no-solution)

private
  both-even : ∀ {x y} → Coprime x y → Even x → Even y → ⊥
  both-even {x} {y} (s , t , c) (a , ha) (b , hb) = no-multiple (+ 2) (+ 1) (s * a + t * b)
    (by3 (+ 1) (- s) (- t) (bezout-eq s t x y c) ha hb (solve (x ∷ y ∷ a ∷ b ∷ s ∷ t ∷ [])))

  even-fourth : ∀ {x} → Even x → Σ ℤ λ k → x * x * (x * x) ≡ + 16 * k
  even-fourth {x} (a , ha) = a * a * (a * a) , by1 ((x * x + + 4 * (a * a)) * (x + + 2 * a)) ha (solve (x ∷ a ∷ []))

  odd-cube : ∀ x y z → Coprime x y → x * x * (x * x) + y * y * (y * y) ≡ z * (z * z) → Odd z
  odd-cube x y z cop e = go (parity z)
    where
    X = x * x * (x * x)
    Y = y * y * (y * y)
    module _ (m : ℤ) (hm : z ≡ + 2 * m) where
      cube : z * (z * z) ≡ + 8 * (m * (m * m))
      cube = by1 (z * z + + 2 * (z * m) + + 4 * (m * m)) hm (solve (z ∷ m ∷ []))
      total : X + Y ≡ + 8 * (m * (m * m))
      total = trans e cube
      mixed : ∀ X Y k l M → X ≡ + 16 * k → Y ≡ + 16 * l + + 1 → X + Y ≡ + 8 * M → ⊥
      mixed X Y k l M hx hy h = no-multiple (+ 8) (+ 1) (M + - (+ 2 * k) + - (+ 2 * l))
        (by3 (+ 1) (+ 1) -[1+ 0 ] hx hy h (solve (X ∷ Y ∷ k ∷ l ∷ M ∷ [])))
      odds : ∀ X Y k l M → X ≡ + 16 * k + + 1 → Y ≡ + 16 * l + + 1 → X + Y ≡ + 8 * M → ⊥
      odds X Y k l M hx hy h = no-multiple (+ 8) (+ 2) (M + - (+ 2 * k) + - (+ 2 * l))
        (by3 (+ 1) (+ 1) -[1+ 0 ] hx hy h (solve (X ∷ Y ∷ k ∷ l ∷ M ∷ [])))
      P : ℤ → Set
      P X = (Σ ℤ λ k → X ≡ + 16 * k) ⊎ (Σ ℤ λ k → X ≡ + 16 * k + + 1)
      cases : Even x ⊎ Odd x → Even y ⊎ Odd y → ⊥
      cases (inj₁ ex) (inj₁ ey) = both-even {x} {y} cop ex ey
      cases (inj₁ ex) (inj₂ oy) = f (even-fourth ex) (odd-fourth oy)
        where
        f : (Σ ℤ λ k → X ≡ + 16 * k) → (Σ ℤ λ k → Y ≡ + 16 * k + + 1) → ⊥
        f (k , hk) (l , hl) = mixed X Y k l (m * (m * m)) hk hl total
      cases (inj₂ ox) (inj₁ ey) = f (odd-fourth ox) (even-fourth ey)
        where
        f : (Σ ℤ λ k → X ≡ + 16 * k + + 1) → (Σ ℤ λ k → Y ≡ + 16 * k) → ⊥
        f (k , hk) (l , hl) = mixed Y X l k (m * (m * m)) hl hk (trans (ZP.+-comm Y X) total)
      cases (inj₂ ox) (inj₂ oy) = f (odd-fourth ox) (odd-fourth oy)
        where
        f : (Σ ℤ λ k → X ≡ + 16 * k + + 1) → (Σ ℤ λ k → Y ≡ + 16 * k + + 1) → ⊥
        f (k , hk) (l , hl) = odds X Y k l (m * (m * m)) hk hl total
    go : Even z ⊎ Odd z → Odd z
    go (inj₂ oz) = oz
    go (inj₁ (m , hm)) = ⊥-elim (cases m hm (parity x) (parity y))

  -- a² + q² = 3m forces 3 ∣ a
  no-three : ∀ a q m → Coprime a (+ 3) → a * a + q * q ≡ + 3 * m → ⊥
  no-three a q m ca e = go (square-mod3 {a} ca) (three q)
    where
    go : (Σ ℤ λ k → a * a ≡ + 3 * k + + 1) → Multiple3 q ⊎ Coprime q (+ 3) → ⊥
    go (k , hk) (inj₁ (r , hr)) = no-multiple (+ 3) (+ 1) (m + - k + - (+ 3 * (r * r)))
      (by3 -[1+ 0 ] (+ 1) (q + + 3 * r) e hk hr (solve (a ∷ q ∷ m ∷ k ∷ r ∷ [])))
    go (k , hk) (inj₂ cq) = go′ (square-mod3 {q} cq)
      where
      go′ : (Σ ℤ λ l → q * q ≡ + 3 * l + + 1) → ⊥
      go′ (l , hl) = no-multiple (+ 3) (+ 2) (m + - k + - l)
        (by3 -[1+ 0 ] (+ 1) (+ 1) e hk hl (solve (a ∷ q ∷ m ∷ k ∷ l ∷ [])))

  cofactor : ∀ a c m w → Coprime a (+ 3) → Coprime c (a * a + - (+ 3 * m)) →
    w * w ≡ c * (a * a + - (+ 3 * m)) → Σ ℤ λ q → a * a ≡ + 3 * m + q * q
  cofactor a c m w a⊥3 cop e = go (coprime-square {D} {c} {w} (coprime-swap {c} {D} cop) (trans (ZP.*-comm D c) (sym e)))
    where
    D = a * a + - (+ 3 * m)
    go : (Σ ℤ λ q → a * a + - (+ 3 * m) ≡ q * q) ⊎ (Σ ℤ λ q → a * a + - (+ 3 * m) ≡ - (q * q)) → Σ ℤ λ q → a * a ≡ + 3 * m + q * q
    go (inj₁ (q , h)) = q , by1 (+ 1) h (solve (a ∷ m ∷ q ∷ []))
    go (inj₂ (q , h)) = ⊥-elim (no-three a q m a⊥3 (by1 (+ 1) h (solve (a ∷ m ∷ q ∷ []))))

  square-coprime : ∀ {a b} → Coprime a b → Coprime (a * a) (b * b)
  square-coprime {a} {b} c = coprime-swap {b * b} {a * a} (coprime-times {b * b} {a} {a} b²⊥a b²⊥a)
    where
    b²⊥a : Coprime (b * b) a
    b²⊥a = coprime-swap {a} {b * b} (coprime-times {a} {b} {b} c c)

  a⊥D : ∀ {a b} → Coprime a (+ 3) → Coprime a b → Coprime a (a * a + - (+ 3 * (b * b)))
  a⊥D {a} {b} a⊥3 a⊥b = shift (coprime-times {a} {+ 3} {b * b} a⊥3 (coprime-times {a} {b} {b} a⊥b a⊥b))
    where
    shift : Coprime a (+ 3 * (b * b)) → Coprime a (a * a + - (+ 3 * (b * b)))
    shift (s , t , e) = bezout (s + t * a) (- t) a (a * a + - (+ 3 * (b * b)))
      (by1 (+ 1) (bezout-eq s t a (+ 3 * (b * b)) e) (solve (a ∷ b ∷ s ∷ t ∷ [])))

  3≢0 : + 3 ≢ + 0
  3≢0 ()
  9≢0 : + 9 ≢ + 0
  9≢0 ()

------------------------------------------------------------------------
-- 3 ∣ b

  three-divides : ∀ x y a b → b ≢ + 0 → Coprime a b →
    x * x ≡ a * (a * a + - (+ 3 * (b * b))) → y * y ≡ b * (+ 3 * (a * a) + - (b * b)) →
    Multiple3 b → ⊥
  three-divides x y a b b≢0 a⊥b hx hy (c , hc) = go (root (euclid-three {y} {y} (c * (+ 3 * (a * a) + - (b * b))) y²))
    where
    a⊥3 : Coprime a (+ 3)
    a⊥3 = coprime-factors {a} {b} {a} {+ 3} (+ 1) c (sym (ZP.*-identityʳ a)) hc a⊥b
    a⊥c : Coprime a c
    a⊥c = coprime-factors {a} {b} {a} {c} (+ 1) (+ 3) (sym (ZP.*-identityʳ a)) (trans hc (ZP.*-comm (+ 3) c)) a⊥b
    y² : y * y ≡ + 3 * (c * (+ 3 * (a * a) + - (b * b)))
    y² = by2 (+ 1) (+ 3 * (a * a) + - (b * b)) hy hc (solve (y ∷ a ∷ b ∷ c ∷ []))
    c⊥D : Coprime c (a * a + - (+ 3 * (c * c)))
    c⊥D = coprime-shift {c} {a * a + - (+ 3 * (c * c))} (a * a) (- (+ 3 * c)) (solve (a ∷ c ∷ []))
      (coprime-times {c} {a} {a} (coprime-swap {a} {c} a⊥c) (coprime-swap {a} {c} a⊥c))
    root : Multiple3 y ⊎ Multiple3 y → Multiple3 y
    root (inj₁ h) = h
    root (inj₂ h) = h
    go : Multiple3 y → ⊥
    go (w , hw) = finish (cofactor a c (c * c) w a⊥3 c⊥D w²)
        (coprime-square {a} {a * a + - (+ 3 * (b * b))} {x} (a⊥D {a} {b} a⊥3 a⊥b) (sym hx))
        (coprime-square {c} {a * a + - (+ 3 * (c * c))} {w} c⊥D (sym w²))
      where
      nine : + 9 * (w * w) ≡ + 9 * (c * (a * a + - (+ 3 * (c * c))))
      nine = by3 (- (y + + 3 * w)) (+ 1) (+ 3 * (a * a) + - (b * b) + - (+ 3 * c * (b + + 3 * c)))
        hw hy hc (solve (y ∷ w ∷ a ∷ b ∷ c ∷ []))
      w² : w * w ≡ c * (a * a + - (+ 3 * (c * c)))
      w² = cancelZ 9≢0 nine
      Sq : ℤ → Set
      Sq a = (Σ ℤ λ p → a ≡ p * p) ⊎ (Σ ℤ λ p → a ≡ - (p * p))
      split : ∀ {a} → Sq a → Σ ℤ λ p → Σ ℤ λ k → (a ≡ p * k) × (a * a ≡ p * p * (p * p))
      split {a} (inj₁ (p , h)) = p , p , h , by1 (a + p * p) h (solve (a ∷ p ∷ []))
      split {a} (inj₂ (p , h)) = p , - p , trans h (solve (p ∷ [])) , by1 (a + - (p * p)) h (solve (a ∷ p ∷ []))
      finish : (Σ ℤ λ q → a * a ≡ + 3 * (c * c) + q * q) → Sq a → Sq c → ⊥
      finish (q , hq) sa sc = last (split sa) (split sc)
        where
        last : (Σ ℤ λ p → Σ ℤ λ k → (a ≡ p * k) × (a * a ≡ p * p * (p * p))) →
               (Σ ℤ λ v → Σ ℤ λ l → (c ≡ v * l) × (c * c ≡ v * v * (v * v))) → ⊥
        last (p , k , ap , a²) (v , l , cv , c²) = no-solution v v≢0
          (p , q , coprime-factors {a} {+ 3} {p} {+ 3} k (+ 1) ap refl a⊥3 ,
           coprime-factors {a} {c} {p} {v} k l ap cv a⊥c ,
           by3 (+ 1) -[1+ 0 ] (+ 3) hq a² c² (solve (a ∷ c ∷ p ∷ q ∷ v ∷ [])))
          where
          c≢0 : c ≢ + 0
          c≢0 = nonzero-factor {b} {c} (+ 3) b≢0 (trans hc (ZP.*-comm (+ 3) c))
          v≢0 : v ≢ + 0
          v≢0 = nonzero-factor {c} {v} l c≢0 cv

------------------------------------------------------------------------
-- The theorem

  parts : ∀ x y a b → a ≢ + 0 → b ≢ + 0 → Coprime a b →
    x * x ≡ a * (a * a + - (+ 3 * (b * b))) → y * y ≡ b * (+ 3 * (a * a) + - (b * b)) → ⊥
  parts x y a b a≢0 b≢0 a⊥b hx hy = go (three a) (three b)
    where
    b⊥a : Coprime b a
    b⊥a = coprime-swap {a} {b} a⊥b
    minus : ∀ {u v} → Coprime u v → Coprime (- u) v
    minus {u} {v} (s , t , e) = bezout (- s) t (- u) v (by1 (+ 1) (bezout-eq s t u v e) (solve (u ∷ v ∷ s ∷ t ∷ [])))
    go : Multiple3 a ⊎ Coprime a (+ 3) → Multiple3 b ⊎ Coprime b (+ 3) → ⊥
    go _ (inj₁ m) = three-divides x y a b b≢0 a⊥b hx hy m
    go (inj₁ (q , hq)) (inj₂ _) = three-divides y x (- b) (- a) (λ h → a≢0 (by1 -[1+ 0 ] h (solve (a ∷ []))))
      (coprime-swap { - a} { - b} (minus {a} { - b} (coprime-swap { - b} {a} (minus {b} {a} b⊥a))))
      (trans hy (solve (a ∷ b ∷ []))) (trans hx (solve (a ∷ b ∷ [])))
      (- q , by1 -[1+ 0 ] hq (solve (a ∷ q ∷ [])))
    go (inj₂ a⊥3) (inj₂ b⊥3) = last
      (cofactor a a (b * b) x a⊥3 (a⊥D {a} {b} a⊥3 a⊥b) hx)
      (cofactor b (- b) (a * a) y b⊥3 (minus {b} {b * b + - (+ 3 * (a * a))} (a⊥D {b} {a} b⊥3 b⊥a)) (trans hy (solve (a ∷ b ∷ []))))
      where
      last : (Σ ℤ λ q → a * a ≡ + 3 * (b * b) + q * q) → (Σ ℤ λ s → b * b ≡ + 3 * (a * a) + s * s) → ⊥
      last (q , h) (s , k) = a≢0 (squares-zero 7 3 1 a s q
        (by2 -[1+ 0 ] -[1+ 2 ] h k (solve (a ∷ b ∷ q ∷ s ∷ []))))

no-fourth-fourth-cube : ∀ x y z → x ≢ + 0 → y ≢ + 0 → Coprime x y →
  x * x * (x * x) + y * y * (y * y) ≡ z * (z * z) → ⊥
no-fourth-fourth-cube x y z x≢0 y≢0 cop e =
  go (gaussian-cube (x * x) (y * y) z x²⊥y² (odd-cube x y z cop e) e)
  where
  x²⊥y² : Coprime (x * x) (y * y)
  x²⊥y² = square-coprime {x} {y} cop
  go : CubeParts (x * x) (y * y) → ⊥
  go (a , b , hx , hy) = parts x y a b
    (nonzero-factor (a * a + - (+ 3 * (b * b))) (nonzero-product x≢0 x≢0) hx)
    (nonzero-factor (+ 3 * (a * a) + - (b * b)) (nonzero-product y≢0 y≢0) hy)
    (coprime-factors {x * x} {y * y} {a} {b} (a * a + - (+ 3 * (b * b))) (+ 3 * (a * a) + - (b * b)) hx hy x²⊥y²)
    hx hy
