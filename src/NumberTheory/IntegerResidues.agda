{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Integer equations modulo small numbers, and sums of squares
--
--   `by1`, `by2`, `by3`: A = B follows from L = R when A − B = c·(L − R)
--       holds identically (two and three hypotheses likewise).
--   `no-multiple`: m·k ≠ c when m does not divide c (decided for literals).
--   `squares-zero`: m x² + n y² + k z² = 0 with m > 0 and n, k ≥ 0
--       gives x = 0.
--   `smaller`: |s| < |v| when v = ks, |k| ≥ 2 and s ≠ 0, the inequality of
--       the descents.
--   `odd-square`, `odd-fourth`, `odd-eighth`: x² ≡ 1 (mod 8),
--       x⁴ ≡ 1 (mod 16) and x⁸ ≡ 1 (mod 32) for odd x.
--   `three`: 3 divides x, or x is coprime to 3; in the second case
--       x² ≡ 1 (mod 3) (`square-mod3`).
--   `euclid-three`: 3 ∣ xy gives 3 ∣ x or 3 ∣ y.
--   `no-three`: a² + q² = 3m has no solution with a coprime to 3.
--
-- A congruence is stated by its quotient, so a contradiction modulo m is an
-- equation m·k = c refuted by `no-multiple`.
------------------------------------------------------------------------
module NumberTheory.IntegerResidues where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Divisibility.Signed as S using (_∣?_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (False; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.CoprimeSquare using (sq-nat)

------------------------------------------------------------------------
-- Linear combinations of equations

private module R = CommutativeRing ZP.+-*-commutativeRing

private
  term : ∀ {L R} c → L ≡ R → c * (L + - R) ≡ + 0
  term {L} c refl = trans (cong (c *_) (ZP.+-inverseʳ L)) (ZP.*-zeroʳ c)

by1 : ∀ {A B L R} c → L ≡ R → A + - B ≡ c * (L + - R) → A ≡ B
by1 {A} {B} c e h = ZP.i-j≡0⇒i≡j A B (trans h (term c e))

by2 : ∀ {A B L R L′ R′} c c′ → L ≡ R → L′ ≡ R′ →
      A + - B ≡ c * (L + - R) + c′ * (L′ + - R′) → A ≡ B
by2 {A} {B} c c′ e e′ h = ZP.i-j≡0⇒i≡j A B (trans h (cong₂ _+_ (term c e) (term c′ e′)))

by3 : ∀ {A B L R L′ R′ L″ R″} c c′ c″ → L ≡ R → L′ ≡ R′ → L″ ≡ R″ →
      A + - B ≡ c * (L + - R) + c′ * (L′ + - R′) + c″ * (L″ + - R″) → A ≡ B
by3 {A} {B} c c′ c″ e e′ e″ h =
  ZP.i-j≡0⇒i≡j A B (trans h (cong₂ _+_ (cong₂ _+_ (term c e) (term c′ e′)) (term c″ e″)))

------------------------------------------------------------------------
-- `Coprime` written with the operations of ℤ, the form read by the ring
-- solver

bezout : ∀ s t x y → s * x + t * y ≡ + 1 → Coprime x y
bezout s t x y e = s , t , e

bezout-eq : ∀ s t x y → s R.* x R.+ t R.* y ≡ + 1 → s * x + t * y ≡ + 1
bezout-eq s t x y e = e

------------------------------------------------------------------------
-- Contradictions modulo m

no-multiple : ∀ m c {_ : False (m ∣? c)} k → m * k ≡ c → ⊥
no-multiple m c {f} k e = toWitnessFalse f (S.divides k (trans (sym e) (ZP.*-comm m k)))

------------------------------------------------------------------------
-- A sum of squares with a positive first coefficient

squares-zero : ∀ m n k x y z →
  + suc m * (x * x) + + n * (y * y) + + k * (z * z) ≡ + 0 → x ≡ + 0
squares-zero m n k x y z e = ZP.∣i∣≡0⇒i≡0 (root ∣ x ∣ X≡0)
  where
  X = ∣ x ∣ ℕ.* ∣ x ∣
  Y = ∣ y ∣ ℕ.* ∣ y ∣
  Z = ∣ z ∣ ℕ.* ∣ z ∣
  part : ∀ m x → + m * (x * x) ≡ + (m ℕ.* (∣ x ∣ ℕ.* ∣ x ∣))
  part m x = trans (cong (+ m *_) (sq-nat x)) (sym (ZP.pos-* m _))
  total : suc m ℕ.* X ℕ.+ n ℕ.* Y ℕ.+ k ℕ.* Z ≡ 0
  total = ZP.+-injective (trans (sym (cong₂ _+_ (cong₂ _+_ (part (suc m) x) (part n y)) (part k z))) e)
  X≡0 : X ≡ 0
  X≡0 = NP.m+n≡0⇒m≡0 X (NP.m+n≡0⇒m≡0 (suc m ℕ.* X) (NP.m+n≡0⇒m≡0 (suc m ℕ.* X ℕ.+ n ℕ.* Y) total))
  root : ∀ n → n ℕ.* n ≡ 0 → n ≡ 0
  root zero _ = refl

square-zero : ∀ {x} → x * x ≡ + 0 → x ≡ + 0
square-zero {x} e = go (ZP.i*j≡0⇒i≡0∨j≡0 x e)
  where
  go : (x ≡ + 0) ⊎ (x ≡ + 0) → x ≡ + 0
  go (inj₁ h) = h
  go (inj₂ h) = h

-- A nonzero product has nonzero factors.
nonzero-factor : ∀ {a x} b → a ≢ + 0 → a ≡ x * b → x ≢ + 0
nonzero-factor b a≢0 e refl = a≢0 (trans e (ZP.*-zeroˡ b))

nonzero-product : ∀ {x y} → x ≢ + 0 → y ≢ + 0 → x * y ≢ + 0
nonzero-product {x} {y} x≢0 y≢0 e = go (ZP.i*j≡0⇒i≡0∨j≡0 x e)
  where
  go : (x ≡ + 0) ⊎ (y ≡ + 0) → ⊥
  go (inj₁ h) = x≢0 h
  go (inj₂ h) = y≢0 h

-- |s| < |v| when v = ks with |k| ≥ 2 and s ≠ 0.
smaller : ∀ {v s} k → 2 ℕ.≤ ∣ k ∣ → s ≢ + 0 → v ≡ k * s → ∣ s ∣ < ∣ v ∣
smaller {v} {s} k 2≤k s≢0 e = subst (∣ s ∣ <_) (sym (trans (cong ∣_∣ e) (ZP.abs-* k s)))
  (go ∣ k ∣ ∣ s ∣ 2≤k (λ h → s≢0 (ZP.∣i∣≡0⇒i≡0 h)))
  where
  go : ∀ m n → 2 ℕ.≤ m → n ≢ 0 → n < m ℕ.* n
  go m zero _ n≢0 = ⊥-elim (n≢0 refl)
  go m (suc n) 2≤m _ = NP.<-≤-trans (NP.m<m+n (suc n) (s≤s ℕ.z≤n)) (NP.*-monoˡ-≤ (suc n) 2≤m)

-- |mx| ≥ 2 for x ≠ 0 and a literal m ≥ 2.
at-least-two : ∀ m x → 2 ℕ.≤ m → x ≢ + 0 → 2 ℕ.≤ ∣ + m * x ∣
at-least-two m x 2≤m x≢0 = subst (2 ℕ.≤_) (sym (ZP.abs-* (+ m) x))
  (NP.≤-trans 2≤m (NP.m≤m*n m ∣ x ∣ {{ℕ.≢-nonZero (λ h → x≢0 (ZP.∣i∣≡0⇒i≡0 h))}}))

------------------------------------------------------------------------
-- Powers of odd integers

odd-square : ∀ {x} → Odd x → Σ ℤ λ k → x * x ≡ + 8 * k + + 1
odd-square {x} (k , e) = go (parity k)
  where
  go : Even k ⊎ Odd k → Σ ℤ λ k → x * x ≡ + 8 * k + + 1
  go (inj₁ (j , f)) = j * (+ 2 * j + + 1) ,
    by2 (x + (+ 2 * k + + 1)) (+ 4 * (k + + 2 * j + + 1)) e f (solve (x ∷ k ∷ j ∷ []))
  go (inj₂ (j , f)) = (+ 2 * j + + 1) * (j + + 1) ,
    by2 (x + (+ 2 * k + + 1)) (+ 4 * (k + + 2 * j + + 2)) e f (solve (x ∷ k ∷ j ∷ []))

private
  square-step : ∀ {x k} m → x ≡ m * k + + 1 → x * x ≡ + 2 * m * (m * k * k) + + 2 * m * k + + 1 + - (m * m * (k * k))
  square-step {x} {k} m e = by1 (x + (m * k + + 1)) e (solve (x ∷ m ∷ k ∷ []))

odd-fourth : ∀ {x} → Odd x → Σ ℤ λ k → x * x * (x * x) ≡ + 16 * k + + 1
odd-fourth {x} o = go (odd-square o)
  where
  go : (Σ ℤ λ k → x * x ≡ + 8 * k + + 1) → Σ ℤ λ k → x * x * (x * x) ≡ + 16 * k + + 1
  go (k , e) = + 4 * (k * k) + k , trans (square-step {x * x} {k} (+ 8) e) (solve (k ∷ []))

odd-eighth : ∀ {x} → Odd x →
  Σ ℤ λ k → x * x * (x * x) * (x * x * (x * x)) ≡ + 32 * k + + 1
odd-eighth {x} o = go (odd-fourth o)
  where
  go : (Σ ℤ λ k → x * x * (x * x) ≡ + 16 * k + + 1) →
       Σ ℤ λ k → x * x * (x * x) * (x * x * (x * x)) ≡ + 32 * k + + 1
  go (k , e) = + 8 * (k * k) + k , trans (square-step {x * x * (x * x)} {k} (+ 16) e) (solve (k ∷ []))

both-even : ∀ {x y} → Coprime x y → Even x → Even y → ⊥
both-even {x} {y} (s , t , c) (a , ha) (b , hb) = no-multiple (+ 2) (+ 1) (s * a + t * b)
  (by3 (+ 1) (- s) (- t) (bezout-eq s t x y c) ha hb (solve (x ∷ y ∷ a ∷ b ∷ s ∷ t ∷ [])))

odd-coprime-2 : ∀ {x} → Odd x → Coprime x (+ 2)
odd-coprime-2 {x} (k , e) = bezout (+ 1) (- k) x (+ 2) (by1 (+ 1) e (solve (x ∷ k ∷ [])))

not-even-odd : ∀ {x} → Even x → Odd x → ⊥
not-even-odd {x} (k , e) (j , f) = no-multiple (+ 2) (+ 1) (k + - j)
  (by2 -[1+ 0 ] (+ 1) e f (solve (x ∷ k ∷ j ∷ [])))

-- The factors of an odd product are odd.
odd-factor : ∀ {x y} → Odd (x * y) → Odd x
odd-factor {x} {y} o = go (parity x)
  where
  go : Even x ⊎ Odd x → Odd x
  go (inj₂ ox) = ox
  go (inj₁ (k , e)) = ⊥-elim (not-even-odd {x * y} (k * y , by1 y e (solve (x ∷ y ∷ k ∷ []))) o)

even-root : ∀ {x} → Even (x * x) → Even x
even-root {x} e = go (parity x)
  where
  go : Even x ⊎ Odd x → Even x
  go (inj₁ ex) = ex
  go (inj₂ (k , f)) = ⊥-elim (not-even-odd {x * x} e (+ 2 * (k * k) + + 2 * k , by1 (x + (+ 2 * k + + 1)) f (solve (x ∷ k ∷ []))))

------------------------------------------------------------------------
-- Divisibility by 3

Multiple3 : ℤ → Set
Multiple3 x = Σ ℤ λ q → x ≡ + 3 * q

three : ∀ x → Multiple3 x ⊎ Coprime x (+ 3)
three x = go (x ℤ.%ℕ 3) (x ℤ./ℕ 3) (n%ℕd<d x 3) (a≡a%ℕn+[a/ℕn]*n x 3)
  where
  go : ∀ r q → r < 3 → x ≡ + r + q * + 3 → Multiple3 x ⊎ Coprime x (+ 3)
  go 0 q _ e = inj₁ (q , by1 (+ 1) e (solve (x ∷ q ∷ [])))
  go 1 q _ e = inj₂ (bezout (+ 1) (- q) x (+ 3) (by1 (+ 1) e (solve (x ∷ q ∷ []))))
  go 2 q _ e = inj₂ (bezout -[1+ 0 ] (q + + 1) x (+ 3) (by1 -[1+ 0 ] e (solve (x ∷ q ∷ []))))
  go (suc (suc (suc _))) q (s≤s (s≤s (s≤s ()))) e

not-multiple3 : ∀ {x} → Multiple3 x → Coprime x (+ 3) → ⊥
not-multiple3 {x} (q , e) (s , t , c) = no-multiple (+ 3) (+ 1) (s * q + t)
  (by2 (+ 1) (- s) (bezout-eq s t x (+ 3) c) e (solve (x ∷ q ∷ s ∷ t ∷ [])))

euclid-three : ∀ {x y} m → x * y ≡ + 3 * m → Multiple3 x ⊎ Multiple3 y
euclid-three {x} {y} m e = go (three x) (three y)
  where
  go : Multiple3 x ⊎ Coprime x (+ 3) → Multiple3 y ⊎ Coprime y (+ 3) → Multiple3 x ⊎ Multiple3 y
  go (inj₁ h) _ = inj₁ h
  go (inj₂ _) (inj₁ h) = inj₂ h
  go (inj₂ cx) (inj₂ cy) = ⊥-elim (not-multiple3 {x * y} (m , e)
    (CP.coprime-sym {+ 3} {x * y} (CP.coprime-* {+ 3} {x} {y} (CP.coprime-sym {x} cx) (CP.coprime-sym {y} cy))))

square-mod3 : ∀ {x} → Coprime x (+ 3) → Σ ℤ λ k → x * x ≡ + 3 * k + + 1
square-mod3 {x} c = go (x ℤ.%ℕ 3) (x ℤ./ℕ 3) (n%ℕd<d x 3) (a≡a%ℕn+[a/ℕn]*n x 3)
  where
  go : ∀ r q → r < 3 → x ≡ + r + q * + 3 → Σ ℤ λ k → x * x ≡ + 3 * k + + 1
  go 0 q _ e = ⊥-elim (not-multiple3 {x} (q , by1 (+ 1) e (solve (x ∷ q ∷ []))) c)
  go 1 q _ e = + 3 * (q * q) + + 2 * q , by1 (x + (+ 1 + q * + 3)) e (solve (x ∷ q ∷ []))
  go 2 q _ e = + 3 * (q * q) + + 4 * q + + 1 , by1 (x + (+ 2 + q * + 3)) e (solve (x ∷ q ∷ []))
  go (suc (suc (suc _))) q (s≤s (s≤s (s≤s ()))) e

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
