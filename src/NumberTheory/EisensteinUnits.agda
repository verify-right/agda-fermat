------------------------------------------------------------------------
-- Units of ℤ[ω] that are ±1 modulo 3
--
-- `unit-one`, `unit-minus-one`: if v·w = 1 in ℤ[ω] and v ≡ ε (mod 3)
-- coordinatewise, with ε = 1 or ε = −1, then v = ε.
--
-- Proof.  N(v)·N(w) = 1 and N ≥ 0 give N(v) = 1.  For v = a + bω,
-- 4N(v) = (2a − b)² + 3b² (`EisensteinGCD.four-norm`), so
-- (2a − b)² + 3b² = 4.  Since 3 ∣ b, b ≠ 0 would give 3b² ≥ 27; so b = 0,
-- (2a)² = 4 and a = ±1.  The congruence a ≡ ε (mod 3) excludes a = −ε,
-- as 3 ∤ 2.  The list of the six units is not used.
--
-- Used in the descent for x³ + y³ = z³ (Ireland–Rosen, Chapter 17; check
-- the exact section): the unit in b³ + v c³ = w a³ is ±1 modulo 3.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinUnits where

open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; _+_; _-_; _*_; ∣_∣)
import Data.Integer.Properties as ℤP
import Data.Integer.Divisibility.Signed as S
import Data.Nat.Base as ℕ
import Data.Nat.Divisibility as ℕD
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
import Relation.Nullary.Decidable as Dec

open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; re; im; norm; _⊗_; _⊕_; ⊖_; oneQ)
open import NumberTheory.EisensteinGCD using (four-norm; size; norm-size)
open import NumberTheory.EisensteinResidue using (Div3)

private
  norm-cong : ∀ {x y} → x E.≋ y → norm x ≡ norm y
  norm-cong (p , q) = cong₂ (λ a b → norm (a +ω b)) p q

-- A unit has norm 1.
unit-norm : ∀ v w → (v ⊗ w) E.≋ oneQ → norm v ≡ + 1
unit-norm v w e = trans (norm-size v) (cong +_ (ℕP.m*n≡1⇒m≡1 (size v) (size w) sizes))
  where
  product : norm v * norm w ≡ + 1
  product = trans (sym (E.norm-* v w)) (norm-cong e)
  sizes : size v ℕ.* size w ≡ 1
  sizes = ℤP.+-injective (trans (ℤP.pos-* (size v) (size w))
    (trans (cong₂ _*_ (sym (norm-size v)) (sym (norm-size w))) product))

private
  sq : ∀ x → x * x ≡ + (∣ x ∣ ℕ.* ∣ x ∣)
  sq (+ m)    = sym (ℤP.pos-* m m)
  sq -[1+ m ] = refl

  -- c² + 3b² = 4 over ℤ becomes ∣c∣² + 3∣b∣² = 4 over ℕ.
  to-ℕ : ∀ c b → + 4 ≡ c * c + + 3 * (b * b) →
         ∣ c ∣ ℕ.* ∣ c ∣ ℕ.+ 3 ℕ.* (∣ b ∣ ℕ.* ∣ b ∣) ≡ 4
  to-ℕ c b eq = ℤP.+-injective (trans (ℤP.pos-+ (∣ c ∣ ℕ.* ∣ c ∣) (3 ℕ.* (∣ b ∣ ℕ.* ∣ b ∣)))
    (trans (cong₂ _+_ (sym (sq c)) (trans (ℤP.pos-* 3 (∣ b ∣ ℕ.* ∣ b ∣))
                                          (cong (+ 3 *_) (sym (sq b)))))
           (sym eq)))

  sq-big : ∀ k → 3 ℕD.∣ ℕ.suc k → 9 ℕ.≤ ℕ.suc k ℕ.* ℕ.suc k
  sq-big k d = ℕP.*-mono-≤ (ℕD.∣⇒≤ d) (ℕD.∣⇒≤ d)

  not-27≤4 : ¬ (27 ℕ.≤ 4)
  not-27≤4 (ℕ.s≤s (ℕ.s≤s (ℕ.s≤s (ℕ.s≤s ()))))

  -- 3 ∣ b and m + 3b² = 4 force b = 0.
  b-zero : ∀ b m → m ℕ.+ 3 ℕ.* (∣ b ∣ ℕ.* ∣ b ∣) ≡ 4 → + 3 S.∣ b → b ≡ + 0
  b-zero b m eq h = go ∣ b ∣ refl (S.∣⇒∣ᵤ h) eq
    where
    go : ∀ k → ∣ b ∣ ≡ k → 3 ℕD.∣ k → m ℕ.+ 3 ℕ.* (k ℕ.* k) ≡ 4 → b ≡ + 0
    go ℕ.zero e _ _ = ℤP.∣i∣≡0⇒i≡0 e
    go (ℕ.suc k) _ d eq′ = ⊥-elim (not-27≤4
      (subst (27 ℕ.≤_) eq′
        (ℕP.≤-trans (ℕP.*-monoʳ-≤ 3 (sq-big k d)) (ℕP.m≤n+m (3 ℕ.* (ℕ.suc k ℕ.* ℕ.suc k)) m))))

  sq-4 : ∀ m → m ℕ.* m ≡ 4 → m ≡ 2
  sq-4 ℕ.zero ()
  sq-4 (ℕ.suc ℕ.zero) ()
  sq-4 (ℕ.suc (ℕ.suc ℕ.zero)) _ = refl
  sq-4 (ℕ.suc (ℕ.suc (ℕ.suc m))) eq = ⊥-elim (absurd
    (subst (9 ℕ.≤_) eq (ℕP.*-mono-≤ (ℕP.m≤m+n 3 m) (ℕP.m≤m+n 3 m))))
    where
    absurd : ¬ (9 ℕ.≤ 4)
    absurd (ℕ.s≤s (ℕ.s≤s (ℕ.s≤s (ℕ.s≤s ()))))

  abs-2 : ∀ x → ∣ x ∣ ≡ 2 → x ≡ + 2 ⊎ x ≡ - + 2
  abs-2 (+ .2) refl = inj₁ refl
  abs-2 -[1+ .1 ] refl = inj₂ refl

  twice : ∀ a → + 2 * a ≡ a + a
  twice a = trans (ℤP.*-distribʳ-+ a (+ 1) (+ 1)) (cong₂ _+_ (ℤP.*-identityˡ a) (ℤP.*-identityˡ a))

  half : ∀ a → a + a ≡ + 2 → a ≡ + 1
  half a eq = ℤP.*-cancelˡ-≡ (+ 2) a (+ 1) (trans (twice a) eq)

  half′ : ∀ a → a + a ≡ - + 2 → a ≡ - + 1
  half′ a eq = ℤP.*-cancelˡ-≡ (+ 2) a (- + 1) (trans (twice a) eq)

  sq-from : ∀ m b → b ≡ + 0 → m ℕ.+ 3 ℕ.* (∣ b ∣ ℕ.* ∣ b ∣) ≡ 4 → m ≡ 4
  sq-from m b b0 eq = trans (sym (ℕP.+-identityʳ m))
    (trans (cong (λ z → m ℕ.+ 3 ℕ.* (∣ z ∣ ℕ.* ∣ z ∣)) (sym b0)) eq)

  b-eq : ∀ a → a + a - + 0 ≡ a + a
  b-eq a = ℤP.+-identityʳ (a + a)

  pick-case : ∀ a → a + a ≡ + 2 ⊎ a + a ≡ - + 2 → a ≡ + 1 ⊎ a ≡ - + 1
  pick-case a (inj₁ p) = inj₁ (half a p)
  pick-case a (inj₂ p) = inj₂ (half′ a p)

  pick : ∀ a → ∣ a + a ∣ ≡ 2 → a ≡ + 1 ⊎ a ≡ - + 1
  pick a h = pick-case a (abs-2 (a + a) h)

  -- v = a + bω is a unit with 3 ∣ b: then b = 0 and a = ±1.
  unit-core : ∀ v w → (v ⊗ w) E.≋ oneQ → + 3 S.∣ im v →
              (re v ≡ + 1 ⊎ re v ≡ - + 1) × im v ≡ + 0
  unit-core v w e h = choice , b0
    where
    eq4 : + 4 ≡ (re v + re v - im v) * (re v + re v - im v) + + 3 * (im v * im v)
    eq4 = trans (sym (cong (+ 4 *_) (unit-norm v w e))) (four-norm (re v) (im v))
    eqN : ∣ re v + re v - im v ∣ ℕ.* ∣ re v + re v - im v ∣ ℕ.+ 3 ℕ.* (∣ im v ∣ ℕ.* ∣ im v ∣) ≡ 4
    eqN = to-ℕ (re v + re v - im v) (im v) eq4
    b0 : im v ≡ + 0
    b0 = b-zero (im v) (∣ re v + re v - im v ∣ ℕ.* ∣ re v + re v - im v ∣) eqN h
    c : re v + re v - im v ≡ re v + re v
    c = trans (cong (λ z → re v + re v - z) b0) (b-eq (re v))
    abs-c : ∣ re v + re v ∣ ≡ 2
    abs-c = sq-4 ∣ re v + re v ∣ (trans (cong (λ z → ∣ z ∣ ℕ.* ∣ z ∣) (sym c))
      (sq-from _ (im v) b0 eqN))
    choice : re v ≡ + 1 ⊎ re v ≡ - + 1
    choice = pick (re v) abs-c

  ¬3∣2 : ¬ (+ 3 S.∣ + 2)
  ¬3∣2 = Dec.from-no (+ 3 S.∣? + 2)

  ¬3∣-2 : ¬ (+ 3 S.∣ -[1+ 1 ])
  ¬3∣-2 = Dec.from-no (+ 3 S.∣? -[1+ 1 ])

private
  -- the coordinate form of the hypotheses of `unit-one` and `unit-minus-one`
  im-div : ∀ (v : Q) (ε : ℤ) → Div3 (v ⊕ ⊖ (ε +ω + 0)) → + 3 S.∣ im v
  im-div v ε (_ , h₂) = subst (+ 3 S.∣_) (ℤP.+-identityʳ (im v)) h₂

  re-div : ∀ (v : Q) (ε : ℤ) → Div3 (v ⊕ ⊖ (ε +ω + 0)) → + 3 S.∣ re v + - ε
  re-div v ε (h₁ , _) = h₁

  one-case : ∀ (v : Q) → Div3 (v ⊕ ⊖ (+ 1 +ω + 0)) →
             (re v ≡ + 1 ⊎ re v ≡ - + 1) × im v ≡ + 0 → v E.≋ (+ 1 +ω + 0)
  one-case v h (inj₁ a , b) = a , b
  one-case v h (inj₂ a , b) = ⊥-elim (¬3∣-2 (subst (λ z → + 3 S.∣ z + - + 1) a (re-div v (+ 1) h)))

  minus-one-case : ∀ (v : Q) → Div3 (v ⊕ ⊖ (- + 1 +ω + 0)) →
             (re v ≡ + 1 ⊎ re v ≡ - + 1) × im v ≡ + 0 → v E.≋ (- + 1 +ω + 0)
  minus-one-case v h (inj₁ a , b) =
    ⊥-elim (¬3∣2 (subst (λ z → + 3 S.∣ z + - (- + 1)) a (re-div v (- + 1) h)))
  minus-one-case v h (inj₂ a , b) = a , b

-- v ≡ 1 (mod 3) and v unit give v = 1.
unit-one : ∀ v w → (v ⊗ w) E.≋ oneQ → Div3 (v ⊕ ⊖ (+ 1 +ω + 0)) → v E.≋ (+ 1 +ω + 0)
unit-one v w e h = one-case v h (unit-core v w e (im-div v (+ 1) h))

-- v ≡ −1 (mod 3) and v unit give v = −1.
unit-minus-one : ∀ v w → (v ⊗ w) E.≋ oneQ → Div3 (v ⊕ ⊖ (- + 1 +ω + 0)) → v E.≋ (- + 1 +ω + 0)
unit-minus-one v w e h = minus-one-case v h (unit-core v w e (im-div v (- + 1) h))
