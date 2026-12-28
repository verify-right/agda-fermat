{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- u⁴ − 3v⁴ = w² has no integer solution with u coprime to 3v and v ≠ 0
--
-- Theorem `no-solution`.  Proof by infinite descent on |v⁴|.
--
--  1. (`parities`) Modulo 8, u and w are odd and v = 2z.
--  2. (`first-split`) P = (u² − w)/2 and R = (u² + w)/2 are coprime,
--     P + R = u² and PR = 12z⁴.  Of the possible factorizations only
--     {p⁴, 12q⁴} is compatible with P + R = u² modulo 3 and 8, so
--     u² = p⁴ + 12q⁴ with p⁴q⁴ = z⁴.
--  3. (`second-split`) (u − p²)/2 and (u + p²)/2 are coprime with product
--     3q⁴ and difference p².  They are r⁴ and 3s⁴ up to a common sign, and
--     modulo 3 the sign is such that p² = r⁴ − 3s⁴, with r⁴s⁴ = q⁴.
--  4. (r, s, p) is a new solution, and v⁴ = 16p⁴r⁴ · s⁴.
------------------------------------------------------------------------
module NumberTheory.QuarticThreeDescent where

open import Data.Nat.Base as ℕ using (ℕ; _<_; s≤s; z≤n)
open import Data.Nat.Induction using (<-rec)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.IntegerResidues
open import NumberTheory.CoprimeFactors

private
  4≢0 : + 4 ≢ + 0
  4≢0 ()

  both-even : ∀ {x y} → Coprime x y → Even x → Even y → ⊥
  both-even {x} {y} (s , t , c) (a , ha) (b , hb) = no-multiple (+ 2) (+ 1) (s * a + t * b)
    (by3 (+ 1) (- s) (- t) (bezout-eq s t x y c) ha hb (solve (x ∷ y ∷ a ∷ b ∷ s ∷ t ∷ [])))

------------------------------------------------------------------------
-- Step 1

  -- 3v⁴ + w² for v odd and w even, and for v and w odd
  w-even : ∀ v w m n → v * v * (v * v) ≡ + 16 * m + + 1 → w ≡ + 2 * n →
    + 3 * (v * v * (v * v)) + w * w ≡ + 3 * (+ 16 * m + + 1) + + 4 * (n * n)
  w-even v w m n hm hn = by2 (+ 3) (w + + 2 * n) hm hn (solve (v ∷ w ∷ m ∷ n ∷ []))

  w-odd : ∀ v w m j → v * v * (v * v) ≡ + 16 * m + + 1 → w * w ≡ + 8 * j + + 1 →
    + 3 * (v * v * (v * v)) + w * w ≡ + 3 * (+ 16 * m + + 1) + (+ 8 * j + + 1)
  w-odd v w m j hm hj = by2 (+ 3) (+ 1) hm hj (solve (v ∷ w ∷ m ∷ j ∷ []))

  even-odd : ∀ u v w → u * u * (u * u) ≡ + 3 * (v * v * (v * v)) + w * w → Even u → Odd v → ⊥
  even-odd u v w e (a , ha) ov = go (odd-fourth ov) (parity w)
    where
    ha4 : u * u * (u * u) ≡ + 16 * (a * a * (a * a))
    ha4 = by1 ((u * u + + 4 * (a * a)) * (u + + 2 * a)) ha (solve (u ∷ a ∷ []))
    go : (Σ ℤ λ m → v * v * (v * v) ≡ + 16 * m + + 1) → Even w ⊎ Odd w → ⊥
    go (m , hm) (inj₁ (n , hn)) = no-multiple (+ 4) (+ 3) (+ 4 * (a * a * (a * a)) + - (+ 12 * m) + - (n * n))
      (by2 -[1+ 0 ] (+ 1) ha4 (trans e (w-even v w m n hm hn)) (fin (u * u * (u * u)) (a * a * (a * a))))
      where
      fin : ∀ U A → + 4 * (+ 4 * A + - (+ 12 * m) + - (n * n)) + - + 3 ≡
        -[1+ 0 ] * (U + - (+ 16 * A)) + + 1 * (U + - (+ 3 * (+ 16 * m + + 1) + + 4 * (n * n)))
      fin U A = solve (U ∷ A ∷ m ∷ n ∷ [])
    go (m , hm) (inj₂ ow) = go′ (odd-square ow)
      where
      go′ : (Σ ℤ λ j → w * w ≡ + 8 * j + + 1) → ⊥
      go′ (j , hj) = no-multiple (+ 8) (+ 4) (+ 2 * (a * a * (a * a)) + - (+ 6 * m) + - j)
        (by2 -[1+ 0 ] (+ 1) ha4 (trans e (w-odd v w m j hm hj)) (fin (u * u * (u * u)) (a * a * (a * a))))
        where
        fin : ∀ U A → + 8 * (+ 2 * A + - (+ 6 * m) + - j) + - + 4 ≡
          -[1+ 0 ] * (U + - (+ 16 * A)) + + 1 * (U + - (+ 3 * (+ 16 * m + + 1) + (+ 8 * j + + 1)))
        fin U A = solve (U ∷ A ∷ m ∷ j ∷ [])

  odd-odd : ∀ u v w → u * u * (u * u) ≡ + 3 * (v * v * (v * v)) + w * w → Odd u → Odd v → ⊥
  odd-odd u v w e ou ov = go (odd-fourth ou) (odd-fourth ov) (parity w)
    where
    go : (Σ ℤ λ i → u * u * (u * u) ≡ + 16 * i + + 1) → (Σ ℤ λ m → v * v * (v * v) ≡ + 16 * m + + 1) →
         Even w ⊎ Odd w → ⊥
    go (i , hi) (m , hm) (inj₁ (n , hn)) = no-multiple (+ 4) (+ 2) (+ 4 * i + - (+ 12 * m) + - (n * n))
      (by1 (+ 1) (trans (sym hi) (trans e (w-even v w m n hm hn))) fin)
      where
      fin : + 4 * (+ 4 * i + - (+ 12 * m) + - (n * n)) + - + 2 ≡
        + 1 * (+ 16 * i + + 1 + - (+ 3 * (+ 16 * m + + 1) + + 4 * (n * n)))
      fin = solve (i ∷ m ∷ n ∷ [])
    go (i , hi) (m , hm) (inj₂ ow) = go′ (odd-square ow)
      where
      go′ : (Σ ℤ λ j → w * w ≡ + 8 * j + + 1) → ⊥
      go′ (j , hj) = no-multiple (+ 8) (+ 3) (+ 2 * i + - (+ 6 * m) + - j)
        (by1 (+ 1) (trans (sym hi) (trans e (w-odd v w m j hm hj))) fin)
        where
        fin : + 8 * (+ 2 * i + - (+ 6 * m) + - j) + - + 3 ≡
          + 1 * (+ 16 * i + + 1 + - (+ 3 * (+ 16 * m + + 1) + (+ 8 * j + + 1)))
        fin = solve (i ∷ m ∷ j ∷ [])

  parities : ∀ u v w → Coprime u v → u * u * (u * u) ≡ + 3 * (v * v * (v * v)) + w * w → Odd u × Even v
  parities u v w cop e = go (parity u) (parity v)
    where
    go : Even u ⊎ Odd u → Even v ⊎ Odd v → Odd u × Even v
    go (inj₂ ou) (inj₁ ev) = ou , ev
    go (inj₂ ou) (inj₂ ov) = ⊥-elim (odd-odd u v w e ou ov)
    go (inj₁ eu) (inj₂ ov) = ⊥-elim (even-odd u v w e eu ov)
    go (inj₁ eu) (inj₁ ev) = ⊥-elim (both-even {u} {v} cop eu ev)

  odd-w : ∀ u z w → Odd u → u * u * (u * u) ≡ + 48 * (z * z * (z * z)) + w * w → Odd w
  odd-w u z w ou e = go (odd-fourth ou) (parity w)
    where
    go : (Σ ℤ λ i → u * u * (u * u) ≡ + 16 * i + + 1) → Even w ⊎ Odd w → Odd w
    go _ (inj₂ ow) = ow
    go (i , hi) (inj₁ (n , hn)) = ⊥-elim (no-multiple (+ 4) (+ 1) (+ 12 * (z * z * (z * z)) + n * n + - (+ 4 * i))
      (by3 -[1+ 0 ] (+ 1) (- (w + + 2 * n)) e hi hn (solve (u ∷ z ∷ w ∷ i ∷ n ∷ []))))

------------------------------------------------------------------------
-- Step 2

  FirstSplit : ℤ → ℤ → Set
  FirstSplit u z = Σ ℤ λ p → Σ ℤ λ q →
    (u * u ≡ p * p * (p * p) + + 12 * (q * q * (q * q))) ×
    ((p * p * (p * p)) * (q * q * (q * q)) ≡ z * z * (z * z)) ×
    Coprime (p * p * (p * p)) (+ 12 * (q * q * (q * q)))

  -- u² = −(a² + 12b²), u² = 4a² + 3b² and u² = −(4a² + 3b²) are impossible
  -- for odd u.
  negative : ∀ u m n x y → Odd u → u * u ≡ - (+ m * (x * x) + + n * (y * y)) → ⊥
  negative u m n x y ou e = not-even-odd {u} (+ 0 , squares-zero 0 m n u x y
    (by1 (+ 1) e (gen (+ m) (+ n)))) ou
    where
    gen : ∀ M N → + 1 * (u * u) + M * (x * x) + N * (y * y) + - + 0 ≡ + 1 * (u * u + - (- (M * (x * x) + N * (y * y))))
    gen M N = solve (M ∷ N ∷ u ∷ x ∷ y ∷ [])

  four-three : ∀ u r s → Odd u → u * u ≡ + 4 * (r * r * (r * r)) + + 3 * (s * s * (s * s)) → ⊥
  four-three u r s ou e = go (odd-square ou) (parity s)
    where
    go : (Σ ℤ λ k → u * u ≡ + 8 * k + + 1) → Even s ⊎ Odd s → ⊥
    go (k , hk) (inj₁ (j , hj)) = no-multiple (+ 4) (+ 1) (r * r * (r * r) + + 12 * (j * j * (j * j)) + - (+ 2 * k))
      (by3 -[1+ 0 ] (+ 1) (- (+ 3 * ((s * s + + 4 * (j * j)) * (s + + 2 * j)))) e hk hj (solve (u ∷ r ∷ s ∷ k ∷ j ∷ [])))
    go (k , hk) (inj₂ os) = go′ (odd-fourth os)
      where
      go′ : (Σ ℤ λ j → s * s * (s * s) ≡ + 16 * j + + 1) → ⊥
      go′ (j , hj) = no-multiple (+ 4) (+ 2) (+ 2 * k + - (r * r * (r * r)) + - (+ 12 * j))
        (by3 (+ 1) -[1+ 0 ] (+ 3) e hk hj (solve (u ∷ r ∷ s ∷ k ∷ j ∷ [])))

  first-split-even : ∀ u z P R → Odd u → z ≢ + 0 → Coprime P R → P + R ≡ u * u →
    P * R ≡ + 12 * (z * z * (z * z)) → Even P → FirstSplit u z
  first-split-even u z P R ou z≢0 cop sum prod (a , ha) = go (parity R) (parity a)
    where
    aR : a * R ≡ + 6 * (z * z * (z * z))
    aR = cancelZ {+ 2} (λ ()) (by2 (+ 1) (- R) prod ha (solve (P ∷ R ∷ a ∷ z ∷ [])))
    four : ∀ b → a ≡ + 2 * b → FirstSplit u z
    four b hb = fin (three-fourth-powers {b} {R} {z} z≢0
        (coprime-factors {P} {R} {b} {R} (+ 4) (+ 1) P≡ (sym (ZP.*-identityʳ R)) cop)
        (cancelZ {+ 2} (λ ()) (by2 (+ 1) (- R) aR hb (solve (a ∷ b ∷ R ∷ z ∷ [])))))
      where
      P≡ : P ≡ b * + 4
      P≡ = by2 (+ 1) (+ 2) ha hb (solve (P ∷ a ∷ b ∷ []))
      sum′ : ∀ B S → b ≡ B → R ≡ S → u * u ≡ + 4 * B + S
      sum′ B S eB eS = trans (sym sum) (by3 (+ 1) (+ 4) (+ 1) P≡ eB eS (solve (P ∷ R ∷ b ∷ B ∷ S ∷ [])))
      fin : ThreeFourthPowers b R z ⊎ ThreeFourthPowers R b z → FirstSplit u z
      fin (inj₁ (r , s , inj₁ (hb , hR) , _)) = ⊥-elim (four-three u r s ou (sum′ _ _ hb hR))
      fin (inj₁ (r , s , inj₂ (hb , hR) , _)) = ⊥-elim (negative u 4 3 (r * r) (s * s) ou
        (trans (sum′ _ _ hb hR) (solve (r ∷ s ∷ []))))
      fin (inj₂ (r , s , inj₂ (hR , hb) , _)) = ⊥-elim (negative u 1 12 (r * r) (s * s) ou
        (trans (sum′ _ _ hb hR) (solve (r ∷ s ∷ []))))
      fin (inj₂ (r , s , inj₁ (hR , hb) , pr)) = r , s ,
        trans (sum′ _ _ hb hR) (solve (r ∷ s ∷ [])) , pr ,
        coprime-factors {R} {P} {r * r * (r * r)} {+ 12 * (s * s * (s * s))} (+ 1) (+ 1)
          (trans hR (sym (ZP.*-identityʳ _)))
          (by2 (+ 1) (+ 4) P≡ hb (solve (P ∷ b ∷ s ∷ [])))
          (coprime-swap {P} {R} cop)
    go : Even R ⊎ Odd R → Even a ⊎ Odd a → FirstSplit u z
    go (inj₁ eR) _ = ⊥-elim (both-even {P} {R} cop (a , ha) eR)
    go (inj₂ _) (inj₁ (b , hb)) = four b hb
    go (inj₂ (i , hi)) (inj₂ (j , hj)) = ⊥-elim (not-even-odd {a * R} (+ 3 * (z * z * (z * z)) , trans aR (solve (z ∷ [])))
      (+ 2 * (i * j) + i + j , by2 R (+ 2 * j + + 1) hj hi (solve (a ∷ R ∷ i ∷ j ∷ []))))

  first-split : ∀ u z w → Odd u → z ≢ + 0 → Coprime (u * u) (+ 12 * (z * z * (z * z))) → Odd w →
    u * u * (u * u) ≡ + 48 * (z * z * (z * z)) + w * w → FirstSplit u z
  first-split u z w ou z≢0 cop (j , hj) e = go (odd-square ou)
    where
    go : (Σ ℤ λ k → u * u ≡ + 8 * k + + 1) → FirstSplit u z
    go (k , hk) = which (parity P) (parity R)
      where
      P = + 4 * k + - j
      R = + 4 * k + j + + 1
      sum : P + R ≡ u * u
      sum = by1 {A = (+ 4 * k + - j) + (+ 4 * k + j + + 1)} -[1+ 0 ] hk (solve (u ∷ k ∷ j ∷ []))
      prod : P * R ≡ + 12 * (z * z * (z * z))
      prod = cancelZ 4≢0 (by3 {A = + 4 * ((+ 4 * k + - j) * (+ 4 * k + j + + 1))} (+ 1) (- (u * u + (+ 8 * k + + 1))) (w + (+ 2 * j + + 1)) e hk hj
        (solve (u ∷ z ∷ w ∷ k ∷ j ∷ [])))
      copPR : Coprime P R
      copPR = coprime-sum-product {P} {R} (coprime-factors {u * u} {+ 12 * (z * z * (z * z))} {P + R} {P * R} (+ 1) (+ 1)
        (trans (sym sum) (sym (ZP.*-identityʳ (P + R)))) (trans (sym prod) (sym (ZP.*-identityʳ (P * R)))) cop)
      which : Even P ⊎ Odd P → Even R ⊎ Odd R → FirstSplit u z
      which (inj₁ eP) _ = first-split-even u z P R ou z≢0 copPR sum prod eP
      which (inj₂ _) (inj₁ eR) = first-split-even u z R P ou z≢0 (coprime-swap {P} {R} copPR)
        (trans (ZP.+-comm R P) sum) (trans (ZP.*-comm R P) prod) eR
      which (inj₂ oP) (inj₂ oR) = ⊥-elim (odd-product oP oR)
        where
        odd-product : Odd P → Odd R → ⊥
        odd-product (a , ha) (b , hb) = no-multiple (+ 2) (+ 1) (a + b + - (+ 4 * k) + + 1)
          (by2 {L = + 4 * k + - j} {L′ = + 4 * k + j + + 1} -[1+ 0 ] -[1+ 0 ] ha hb (solve (k ∷ j ∷ a ∷ b ∷ [])))

------------------------------------------------------------------------
-- Step 3

  coprime-difference : ∀ {P R d m} → R + - P ≡ d → P * R ≡ m → Coprime d m → Coprime P R
  coprime-difference {P} {R} refl refl (s , t , c) = bezout (- s) (s + t * P) P R
    (by1 (+ 1) (bezout-eq s t (R + - P) (P * R) c) (solve (P ∷ R ∷ s ∷ t ∷ [])))

  -- p² + r⁴ = 3m is impossible when 3 does not divide r.
  wrong-sign : ∀ p r m → Coprime r (+ 3) → p * p + r * r * (r * r) ≡ + 3 * m → ⊥
  wrong-sign p r m cr e = go (square-mod3 {r} cr) (three p)
    where
    go : (Σ ℤ λ k → r * r ≡ + 3 * k + + 1) → Multiple3 p ⊎ Coprime p (+ 3) → ⊥
    go (k , hk) (inj₁ (q , hq)) = no-multiple (+ 3) (+ 1) (m + - (+ 3 * (q * q)) + - (+ 3 * (k * k) + + 2 * k))
      (by3 -[1+ 0 ] (r * r + (+ 3 * k + + 1)) (p + + 3 * q) e hk hq (solve (p ∷ r ∷ m ∷ k ∷ q ∷ [])))
    go (k , hk) (inj₂ cp) = go′ (square-mod3 {p} cp)
      where
      go′ : (Σ ℤ λ l → p * p ≡ + 3 * l + + 1) → ⊥
      go′ (l , hl) = no-multiple (+ 3) (+ 2) (m + - l + - (+ 3 * (k * k) + + 2 * k))
        (by3 -[1+ 0 ] (r * r + (+ 3 * k + + 1)) (+ 1) e hk hl (solve (p ∷ r ∷ m ∷ k ∷ l ∷ [])))

  SecondSplit : ℤ → ℤ → Set
  SecondSplit p q = Σ ℤ λ r → Σ ℤ λ s →
    (r * r * (r * r) ≡ + 3 * (s * s * (s * s)) + p * p) ×
    ((r * r * (r * r)) * (s * s * (s * s)) ≡ q * q * (q * q)) ×
    Coprime r (+ 3) × Coprime r s

  roots-coprime : ∀ {a b} r s → Coprime a b → SameSign a b (r * r * (r * r)) (+ 3 * (s * s * (s * s))) →
    Coprime r (+ 3) × Coprime r s
  roots-coprime {a} {b} r s cop (inj₁ (ha , hb)) =
    coprime-factors {a} {b} {r} {+ 3} (r * (r * r)) (s * s * (s * s)) (trans ha (solve (r ∷ []))) hb cop ,
    coprime-factors {a} {b} {r} {s} (r * (r * r)) (+ 3 * (s * (s * s))) (trans ha (solve (r ∷ []))) (trans hb (solve (s ∷ []))) cop
  roots-coprime {a} {b} r s cop (inj₂ (ha , hb)) =
    coprime-factors {a} {b} {r} {+ 3} (- (r * (r * r))) (- (s * s * (s * s))) (trans ha (solve (r ∷ []))) (trans hb (solve (s ∷ []))) cop ,
    coprime-factors {a} {b} {r} {s} (- (r * (r * r))) (- (+ 3 * (s * (s * s)))) (trans ha (solve (r ∷ []))) (trans hb (solve (s ∷ []))) cop

  second-split : ∀ u p q → Odd u → Odd (p * p) → q ≢ + 0 → Coprime (p * p) (+ 3 * (q * q * (q * q))) →
    u * u ≡ p * p * (p * p) + + 12 * (q * q * (q * q)) → SecondSplit p q
  second-split u p q (k , hk) (j , hj) q≢0 cop e = go (three-fourth-powers {P} {R} {q} q≢0 copPR prod)
    where
    P = k + - j
    R = k + j + + 1
    diff : R + - P ≡ p * p
    diff = by1 {A = (k + j + + 1) + - (k + - j)} -[1+ 0 ] hj (solve (p ∷ k ∷ j ∷ []))
    prod : P * R ≡ + 3 * (q * q * (q * q))
    prod = cancelZ 4≢0 (by3 {A = + 4 * ((k + - j) * (k + j + + 1))} (+ 1) (- (u + (+ 2 * k + + 1))) (p * p + (+ 2 * j + + 1)) e hk hj
      (solve (u ∷ p ∷ q ∷ k ∷ j ∷ [])))
    copPR : Coprime P R
    copPR = coprime-difference {P} {R} diff prod cop
    difference : ∀ X Y → P ≡ X → R ≡ Y → p * p ≡ Y + - X
    difference X Y eX eY = trans (sym diff) (by2 {A = (k + j + + 1) + - (k + - j)} {L = k + - j} {L′ = k + j + + 1} -[1+ 0 ] (+ 1) eX eY (solve (k ∷ j ∷ X ∷ Y ∷ [])))
    go : ThreeFourthPowers P R q ⊎ ThreeFourthPowers R P q → SecondSplit p q
    go (inj₁ (r , s , sg@(inj₁ (hP , hR)) , pr)) = ⊥-elim (wrong-sign p r (s * s * (s * s))
      (proj₁ (roots-coprime {P} {R} r s copPR sg))
      (by1 (+ 1) (difference _ _ hP hR) (solve (p ∷ r ∷ s ∷ []))))
    go (inj₁ (r , s , sg@(inj₂ (hP , hR)) , pr)) = r , s ,
      by1 -[1+ 0 ] (difference _ _ hP hR) (solve (p ∷ r ∷ s ∷ [])) , pr , roots-coprime {P} {R} r s copPR sg
    go (inj₂ (r , s , sg@(inj₁ (hR , hP)) , pr)) = r , s ,
      by1 -[1+ 0 ] (difference _ _ hP hR) (solve (p ∷ r ∷ s ∷ [])) , pr ,
      roots-coprime {R} {P} r s (coprime-swap {P} {R} copPR) sg
    go (inj₂ (r , s , sg@(inj₂ (hR , hP)) , pr)) = ⊥-elim (wrong-sign p r (s * s * (s * s))
      (proj₁ (roots-coprime {R} {P} r s (coprime-swap {P} {R} copPR) sg))
      (by1 (+ 1) (difference _ _ hP hR) (solve (p ∷ r ∷ s ∷ []))))

------------------------------------------------------------------------
-- Step 4 and the descent

Solution : ℤ → Set
Solution v = Σ ℤ λ u → Σ ℤ λ w → Coprime u (+ 3) × Coprime u v ×
  (u * u * (u * u) ≡ + 3 * (v * v * (v * v)) + w * w)

private
  size : ℤ → ℕ
  size v = ∣ v * v * (v * v) ∣

  fourth-nonzero : ∀ {x} → x ≢ + 0 → x * x * (x * x) ≢ + 0
  fourth-nonzero {x} h = nonzero-product {x * x} {x * x} (nonzero-product {x} {x} h h) (nonzero-product {x} {x} h h)

  -- p⁴q⁴ = z⁴ and z ≠ 0 give p, q ≠ 0.
  roots-nonzero : ∀ p q z → z ≢ + 0 → (p * p * (p * p)) * (q * q * (q * q)) ≡ z * z * (z * z) → p ≢ + 0 × q ≢ + 0
  roots-nonzero p q z h e =
    nonzero-factor {z * z * (z * z)} {p} (p * (p * p) * (q * q * (q * q))) (fourth-nonzero h) (trans (sym e) (solve (p ∷ q ∷ []))) ,
    nonzero-factor {z * z * (z * z)} {q} (q * (q * q) * (p * p * (p * p))) (fourth-nonzero h) (trans (sym e) (solve (p ∷ q ∷ [])))

  step : ∀ v → v ≢ + 0 → Solution v → Σ ℤ λ s → s ≢ + 0 × Solution s × size s < size v
  step v v≢0 (u , w , c3 , cv , e) = go₁ (parities u v w cv e)
    where
    go₁ : Odd u × Even v → Σ ℤ λ s → s ≢ + 0 × Solution s × size s < size v
    go₁ (ou , z , hz) = go₂ (first-split u z w ou z≢0 cop12 (odd-w u z w ou e48) e48)
      where
      z≢0 : z ≢ + 0
      z≢0 = nonzero-factor {v} {z} (+ 2) v≢0 (trans hz (ZP.*-comm (+ 2) z))
      e48 : u * u * (u * u) ≡ + 48 * (z * z * (z * z)) + w * w
      e48 = by2 (+ 1) (+ 3 * ((v * v + + 4 * (z * z)) * (v + + 2 * z))) e hz (solve (u ∷ v ∷ w ∷ z ∷ []))
      cz : Coprime u z
      cz = coprime-factors {u} {v} {u} {z} (+ 1) (+ 2) (sym (ZP.*-identityʳ u)) (trans hz (ZP.*-comm (+ 2) z)) cv
      c12 : Coprime u (+ 12 * (z * z * (z * z)))
      c12 = coprime-times {u} {+ 12} {z * z * (z * z)}
        (coprime-times {u} {+ 3} {+ 4} c3 (coprime-times {u} {+ 2} {+ 2} (odd-coprime-2 {u} ou) (odd-coprime-2 {u} ou)))
        (coprime-times {u} {z * z} {z * z} (coprime-times {u} {z} {z} cz cz) (coprime-times {u} {z} {z} cz cz))
      cop12 : Coprime (u * u) (+ 12 * (z * z * (z * z)))
      cop12 = coprime-swap {+ 12 * (z * z * (z * z))} {u * u}
        (coprime-times {+ 12 * (z * z * (z * z))} {u} {u} (coprime-swap {u} c12) (coprime-swap {u} c12))
      go₂ : FirstSplit u z → Σ ℤ λ s → s ≢ + 0 × Solution s × size s < size v
      go₂ (p , q , hu , pq , cpq) = go₃ (second-split u p q ou odd-p² q≢0 cop3 hu)
        where
        p≢0 = proj₁ (roots-nonzero p q z z≢0 pq)
        q≢0 = proj₂ (roots-nonzero p q z z≢0 pq)
        cop3 : Coprime (p * p) (+ 3 * (q * q * (q * q)))
        cop3 = coprime-factors {p * p * (p * p)} {+ 12 * (q * q * (q * q))} {p * p} {+ 3 * (q * q * (q * q))}
          (p * p) (+ 4) refl (solve (q ∷ [])) cpq
        odd-p² : Odd (p * p)
        odd-p² = odd-from (parity (p * p)) (odd-square ou)
          where
          odd-from : Even (p * p) ⊎ Odd (p * p) → (Σ ℤ λ k → u * u ≡ + 8 * k + + 1) → Odd (p * p)
          odd-from (inj₂ o) _ = o
          odd-from (inj₁ (a , ha)) (k , hk) = ⊥-elim (no-multiple (+ 2) (+ 1)
            (+ 2 * (a * a) + + 6 * (q * q * (q * q)) + - (+ 4 * k))
            (by3 -[1+ 0 ] (+ 1) (- (p * p + + 2 * a)) hu hk ha (solve (u ∷ p ∷ q ∷ k ∷ a ∷ []))))
        go₃ : SecondSplit p q → Σ ℤ λ s → s ≢ + 0 × Solution s × size s < size v
        go₃ (r , s , hr , rs , cr3 , crs) = s , s≢0 , (r , p , cr3 , crs , hr) ,
          smaller {v * v * (v * v)} {s * s * (s * s)} (+ 16 * K) (at-least-two 16 K (s≤s (s≤s z≤n)) K≢0)
            (fourth-nonzero s≢0) v4
          where
          r≢0 = proj₁ (roots-nonzero r s q q≢0 rs)
          s≢0 = proj₂ (roots-nonzero r s q q≢0 rs)
          K = (p * p * (p * p)) * (r * r * (r * r))
          K≢0 : K ≢ + 0
          K≢0 = nonzero-product {p * p * (p * p)} {r * r * (r * r)} (fourth-nonzero p≢0) (fourth-nonzero r≢0)
          v4 : v * v * (v * v) ≡ + 16 * K * (s * s * (s * s))
          v4 = by3 {B = + 16 * ((p * p * (p * p)) * (r * r * (r * r))) * (s * s * (s * s))} ((v * v + + 4 * (z * z)) * (v + + 2 * z)) -[1+ 15 ] (-[1+ 15 ] * (p * p * (p * p))) hz pq rs
            (solve (v ∷ z ∷ p ∷ q ∷ r ∷ s ∷ []))

no-solution : ∀ v → v ≢ + 0 → Solution v → ⊥
no-solution v v≢0 sol = <-rec (λ n → ∀ v → size v ≡ n → v ≢ + 0 → Solution v → ⊥) go (size v) v refl v≢0 sol
  where
  go : ∀ n → (∀ {m} → m < n → ∀ v → size v ≡ m → v ≢ + 0 → Solution v → ⊥) →
       ∀ v → size v ≡ n → v ≢ + 0 → Solution v → ⊥
  go _ rec v refl v≢0 sol = use (step v v≢0 sol)
    where
    use : (Σ ℤ λ s → s ≢ + 0 × Solution s × size s < size v) → ⊥
    use (s , s≢0 , sol′ , lt) = rec lt s refl s≢0 sol′
