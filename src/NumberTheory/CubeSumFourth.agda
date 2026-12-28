{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- x³ + y³ = z⁴ has no solution in coprime nonzero integers
--
-- Theorem `no-cube-sum-fourth`.
--
-- Let s = x + y and N = x² − xy + y² = s² − 3xy, so sN = z⁴.
--
--  * 3 ∤ s (`prime-to-three`): s = p⁴ and N = q⁴.  N is the norm of the
--    Eisenstein integer x + (x − y)ω, whose trace is s, so this integer is
--    ±(g + hω)⁴.  With T = 2g − h and v = 3g(g − h) the trace of (g + hω)⁴ is
--    2v² − T⁴.  Hence p⁴ + T⁴ = 2v², impossible modulo 3, or T⁴ = p⁴ + 2v²,
--    that is (Tp)⁴ + v⁴ = (p⁴ + v²)², excluded by `fermat-42-sq`.
--  * 3 ∣ s (`multiple-of-three`): s = 27p⁴, N = 3q⁴ and
--    4q⁴ = (x − y)² + 243p⁸.  Factoring 243p⁸ gives a pair excluded by
--    `no-pair`.
------------------------------------------------------------------------
module NumberTheory.CubeSumFourth where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.IntegerResidues
open import NumberTheory.CoprimeFactors
open import NumberTheory.EisensteinPowers using (FourthRoot; fourth-root)
open import NumberTheory.EighthPowerDescent using (pair; no-pair; split; Split)
open import NumberTheory.FermatFour using (fermat-42-sq)

private
  zero-factor : ∀ {a b} → a ≡ + 0 → a * b ≡ + 0
  zero-factor {a} {b} refl = ZP.*-zeroˡ b

  factor-nonzero : ∀ {a b c} → c ≢ + 0 → a * b ≡ (c * c * (c * c)) → a ≢ + 0
  factor-nonzero {a} {b} {c} c≢0 h a≡0 =
    nonzero-product {c * c} {c * c} (nonzero-product {c} {c} c≢0 c≢0) (nonzero-product {c} {c} c≢0 c≢0) (trans (sym h) (zero-factor {a} {b} a≡0))

  root-nonzero : ∀ {a p} → a ≢ + 0 → a ≡ (p * p * (p * p)) → p ≢ + 0
  root-nonzero {a} {p} a≢0 h p≡0 = a≢0 (trans h (zero-factor {p * p} {p * p} (zero-factor {p} {p} p≡0)))

  coprime-root : ∀ {a p m} → a ≡ (p * p * (p * p)) → Coprime a m → Coprime p m
  coprime-root {a} {p} {m} h = coprime-factors {a} {m} {p} {m} (p * (p * p)) (+ 1) (trans h (solve (p ∷ []))) (sym (ZP.*-identityʳ m))

------------------------------------------------------------------------
-- 3 ∤ x + y

  -- p⁴ = 2v² − T⁴
  trace-plus : ∀ p g h → Coprime p (+ 3) →
    (p * p * (p * p)) ≡ + 2 * ((+ 3 * (g * (g + - h))) * (+ 3 * (g * (g + - h)))) + - ((+ 2 * g + - h) * (+ 2 * g + - h) * ((+ 2 * g + - h) * (+ 2 * g + - h))) → ⊥
  trace-plus p g h p⊥3 e = go (g * (g + - h)) (+ 2 * g + - h) e
    where
    go : ∀ v T → (p * p * (p * p)) ≡ + 2 * ((+ 3 * v) * (+ 3 * v)) + - (T * T * (T * T)) → ⊥
    go v T e = no-three (p * p) (T * T) (+ 6 * (v * v))
      (coprime-swap {+ 3} {p * p} (coprime-times {+ 3} {p} {p} (coprime-swap {p} {+ 3} p⊥3) (coprime-swap {p} {+ 3} p⊥3)))
      (by1 (+ 1) e (solve (p ∷ v ∷ T ∷ [])))

  -- T⁴ = p⁴ + 2v²
  trace-minus : ∀ p v T → p ≢ + 0 → v ≢ + 0 → (p * p * (p * p)) ≡ - (+ 2 * (v * v) + - (T * T * (T * T))) → ⊥
  trace-minus p v T p≢0 v≢0 e = fermat-42-sq (T * p) v ((p * p * (p * p)) + v * v) (nonzero-product {T} {p} T≢0 p≢0) v≢0
    (by1 (- (p * p * (p * p))) e (solve (p ∷ v ∷ T ∷ [])))
    where
    T≢0 : T ≢ + 0
    T≢0 T≡0 = v≢0 (squares-zero 1 1 0 v (p * p) (+ 0) (vanish T≡0 e))
      where
      vanish : ∀ {T} → T ≡ + 0 → (p * p * (p * p)) ≡ - (+ 2 * (v * v) + - (T * T * (T * T))) → + 2 * (v * v) + + 1 * ((p * p) * (p * p)) + + 0 * (+ 0 * + 0) ≡ + 0
      vanish refl e = by1 (+ 1) e (solve (p ∷ v ∷ []))

  prime-to-three : ∀ x y p q → x ≢ + 0 → y ≢ + 0 → Coprime (x + y) (+ 3) → Coprime (x + y) (x * x + - (x * y) + y * y) →
    p ≢ + 0 → x + y ≡ (p * p * (p * p)) → x * x + - (x * y) + y * y ≡ (q * q * (q * q)) → ⊥
  prime-to-three x y p q x≢0 y≢0 s⊥3 s⊥N p≢0 hs hN = go (fourth-root x (x + - y) q cop (trans (norm x y) hN))
    where
    norm : ∀ x y → x * x + - (x * (x + - y)) + (x + - y) * (x + - y) ≡ x * x + - (x * y) + y * y
    norm x y = solve (x ∷ y ∷ [])
    trace : ∀ x y → + 2 * x + - (x + - y) ≡ x + y
    trace x y = solve (x ∷ y ∷ [])
    cop : Coprime (x * x + - (x * (x + - y)) + (x + - y) * (x + - y)) (+ 2 * x + - (x + - y))
    cop = coprime-factors {x * x + - (x * y) + y * y} {x + y} (+ 1) (+ 1)
      (trans (sym (norm x y)) (sym (ZP.*-identityʳ _))) (trans (sym (trace x y)) (sym (ZP.*-identityʳ _)))
      (coprime-swap {x + y} {x * x + - (x * y) + y * y} s⊥N)
    p⊥3 : Coprime p (+ 3)
    p⊥3 = coprime-root {x + y} {p} {+ 3} hs s⊥3
    go : FourthRoot x (x + - y) → ⊥
    go (g , h , inj₁ (hx , hb)) = trace-plus p g h p⊥3
      (by3 (- + 1) (+ 2) (- + 1) hs hx hb (solve (x ∷ y ∷ p ∷ g ∷ h ∷ [])))
    go (g , h , inj₂ (hx , hb)) = trace-minus p (+ 3 * (g * (g + - h))) (+ 2 * g + - h) p≢0
      (nonzero-product {+ 3} {g * (g + - h)} (λ ()) (nonzero-product {g} {g + - h} g≢0 g-h≢0))
      (by3 (- + 1) (+ 2) (- + 1) hs hx hb (solve (x ∷ y ∷ p ∷ g ∷ h ∷ [])))
      where
      g≢0 : g ≢ + 0
      g≢0 = nonzero-factor {x} {g} (- ((g + - (+ 2 * h)) * (g * g + - (h * h) + (+ 2 * (g * h) + - (h * h))))) x≢0
        (by1 (+ 1) hx (solve (x ∷ g ∷ h ∷ [])))
      g-h≢0 : g + - h ≢ + 0
      g-h≢0 = nonzero-factor {y} {g + - h} (- ((g + h) * (g * g + - (h * h) + - (+ 2 * (+ 2 * (g * h) + - (h * h)))))) y≢0
        (by2 (+ 1) (- + 1) hx hb (solve (x ∷ y ∷ g ∷ h ∷ [])))

------------------------------------------------------------------------
-- 3 ∣ x + y

  -- 4q⁴ = δ² + 243p⁸
  norm-eight : ∀ p q δ → p ≢ + 0 → Coprime (p * p * (p * p)) (q * q * (q * q)) → Coprime q (+ 3) → + 4 * (q * q * (q * q)) ≡ δ * δ + + 243 * (p * p * (p * p) * (p * p * (p * p))) → ⊥
  norm-eight p q δ p≢0 P⊥Q q⊥3 e = go (parity p)
    where
    nonzero⁴ : ∀ {p} → p ≢ + 0 → (p * p * (p * p)) ≢ + 0
    nonzero⁴ {p} n = nonzero-product {p * p} {p * p} (nonzero-product {p} {p} n n) (nonzero-product {p} {p} n n)
    nonzero⁸ : ∀ {p} → p ≢ + 0 → (p * p * (p * p) * (p * p * (p * p))) ≢ + 0
    nonzero⁸ {p} n = nonzero-product {(p * p * (p * p))} {(p * p * (p * p))} (nonzero⁴ {p} n) (nonzero⁴ {p} n)
    q⊥p : Coprime q p
    q⊥p = coprime-root {(q * q * (q * q))} {q} {p} refl (coprime-swap {p} {(q * q * (q * q))} (coprime-root {(p * p * (p * p))} {p} {(q * q * (q * q))} refl P⊥Q))
    power⁸ : ∀ {a r} → Coprime a r → Coprime a (r * r * (r * r) * (r * r * (r * r)))
    power⁸ {a} {r} c = coprime-times {a} {(r * r * (r * r))} {(r * r * (r * r))} c⁴ c⁴
      where
      c² : Coprime a (r * r)
      c² = coprime-times {a} {r} {r} c c
      c⁴ : Coprime a (r * r * (r * r))
      c⁴ = coprime-times {a} {r * r} {r * r} c² c²
    q⊥243 : Coprime q (+ 243)
    q⊥243 = coprime-times {q} {+ 3} {+ 81} q⊥3 (coprime-times {q} {+ 9} {+ 9} nine nine)
      where
      nine : Coprime q (+ 9)
      nine = coprime-times {q} {+ 3} {+ 3} q⊥3 q⊥3
    square-left : ∀ {a m} → Coprime a m → Coprime (a * a) m
    square-left {a} {m} c = coprime-swap {m} {a * a} (coprime-times {m} {a} {a} (coprime-swap {a} {m} c) (coprime-swap {a} {m} c))
    go : Even p ⊎ Odd p → ⊥
    go (inj₂ op) = no-pair 0 p
      (pair (+ 2 * (q * q) + - δ) (+ 2 * (q * q) + δ) (+ 2 * q) (+ 1) cop sum (inj₁ refl) (product (p * p * (p * p) * (p * p * (p * p))) e) (nonzero⁸ {p} p≢0))
      where
      sum : (+ 2 * (q * q) + - δ) + (+ 2 * (q * q) + δ) ≡ (+ 2 * q) * (+ 2 * q)
      sum = solve (q ∷ δ ∷ [])
      product : ∀ D → + 4 * (q * q * (q * q)) ≡ δ * δ + + 243 * D → (+ 2 * (q * q) + - δ) * (+ 2 * (q * q) + δ) ≡ + 1 * (+ 243 * (+ 1 * + 1 * D))
      product D e = by1 (+ 1) e (solve (q ∷ δ ∷ D ∷ []))
      2q⊥ : Coprime (+ 2 * q) (+ 1 * (+ 243 * (+ 1 * + 1 * (p * p * (p * p) * (p * p * (p * p))))))
      2q⊥ = coprime-swap {+ 1 * (+ 243 * (+ 1 * + 1 * (p * p * (p * p) * (p * p * (p * p)))))} {+ 2 * q}
        (coprime-times {+ 1 * (+ 243 * (+ 1 * + 1 * (p * p * (p * p) * (p * p * (p * p)))))} {+ 2} {q}
          (coprime-swap {+ 2} {+ 1 * (+ 243 * (+ 1 * + 1 * (p * p * (p * p) * (p * p * (p * p)))))} (unit {+ 2} (bezout (- + 121) (+ 1) (+ 2) (+ 243) refl)
            (power⁸ {+ 2} {p} (coprime-swap {p} {+ 2} (odd-coprime-2 {p} op)))))
          (coprime-swap {q} {+ 1 * (+ 243 * (+ 1 * + 1 * (p * p * (p * p) * (p * p * (p * p)))))} (unit {q} q⊥243 (power⁸ {q} {p} q⊥p))))
        where
        unit : ∀ {a} → Coprime a (+ 243) → Coprime a (p * p * (p * p) * (p * p * (p * p))) → Coprime a (+ 1 * (+ 243 * (+ 1 * + 1 * (p * p * (p * p) * (p * p * (p * p))))))
        unit {a} c c′ = subst (Coprime a) (strip (p * p * (p * p) * (p * p * (p * p)))) (coprime-times {a} {+ 243} {(p * p * (p * p) * (p * p * (p * p)))} c c′)
          where
          strip : ∀ D → + 243 * D ≡ + 1 * (+ 243 * (+ 1 * + 1 * D))
          strip D = solve (D ∷ [])
      cop : Coprime (+ 2 * (q * q) + - δ) (+ 2 * (q * q) + δ)
      cop = coprime-sum-product {+ 2 * (q * q) + - δ} {+ 2 * (q * q) + δ}
        (transport sum (product (p * p * (p * p) * (p * p * (p * p))) e) (square-left {+ 2 * q} 2q⊥))
        where
        transport : ∀ {a b a′ b′} → a ≡ a′ → b ≡ b′ → Coprime a′ b′ → Coprime a b
        transport refl refl c = c
    go (inj₁ (r , hr)) = halve (parity δ)
      where
      oq : Odd q
      oq = pick (parity q)
        where
        even⁴ : ∀ x → Even x → Even (x * x * (x * x))
        even⁴ x (k , h) = k * (x * (x * x)) , trans (cong (λ a → a * x * (x * x)) h) (solve (k ∷ x ∷ []))
        pick : Even q ⊎ Odd q → Odd q
        pick (inj₂ o) = o
        pick (inj₁ e) = ⊥-elim (both-even {(p * p * (p * p))} {(q * q * (q * q))} P⊥Q (even⁴ p (r , hr)) (even⁴ q e))
      e′ : + 4 * (q * q * (q * q)) ≡ δ * δ + + 256 * (+ 243 * (r * r * (r * r) * (r * r * (r * r))))
      e′ = trans e (cong (λ D → δ * δ + D) (trans (cong (+ 243 *_) p⁸) (swap (r * r * (r * r) * (r * r * (r * r))))))
        where
        p⁸ : (p * p * (p * p) * (p * p * (p * p))) ≡ + 256 * (r * r * (r * r) * (r * r * (r * r)))
        p⁸ = trans (cong (λ p → (p * p * (p * p) * (p * p * (p * p)))) hr) (solve (r ∷ []))
        swap : ∀ D → + 243 * (+ 256 * D) ≡ + 256 * (+ 243 * D)
        swap D = solve (D ∷ [])
      halve : Even δ ⊎ Odd δ → ⊥
      halve (inj₂ (i , hi)) = no-multiple (+ 4) (+ 1) ((q * q * (q * q)) + - (i * i) + - i + - (+ 64 * (+ 243 * (r * r * (r * r) * (r * r * (r * r))))))
        (odd-delta (r * r * (r * r) * (r * r * (r * r))) e′)
        where
        odd-delta : ∀ D → + 4 * (q * q * (q * q)) ≡ δ * δ + + 256 * (+ 243 * D) → + 4 * ((q * q * (q * q)) + - (i * i) + - i + - (+ 64 * (+ 243 * D))) ≡ + 1
        odd-delta D e = by2 (+ 1) (δ + (+ 2 * i + + 1)) e hi (solve (q ∷ δ ∷ i ∷ D ∷ []))
      halve (inj₁ (f , hf)) = finish (split (q * q) (- (+ 243 * (+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r)))))) f (odd-square′ oq) q²⊥M (quarter (r * r * (r * r) * (r * r * (r * r))) e′))
        where
        odd-square′ : Odd q → Odd (q * q)
        odd-square′ (i , hi) = + 2 * (i * i) + + 2 * i , by1 (q + (+ 2 * i + + 1)) hi (solve (q ∷ i ∷ []))
        quarter : ∀ D → + 4 * (q * q * (q * q)) ≡ δ * δ + + 256 * (+ 243 * D) → q * q * (q * q) + + 4 * - (+ 243 * (+ 4 * + 4 * D)) ≡ f * f
        quarter D e = cancelZ {+ 4} (λ ()) (by2 (+ 1) (δ + + 2 * f) e hf (solve (q ∷ δ ∷ f ∷ D ∷ [])))
        q⊥2 : Coprime q (+ 2)
        q⊥2 = odd-coprime-2 {q} oq
        q⊥4 : Coprime q (+ 4)
        q⊥4 = coprime-times {q} {+ 2} {+ 2} q⊥2 q⊥2
        q⊥r : Coprime q r
        q⊥r = coprime-factors {q} {p} {q} {r} (+ 1) (+ 2) (sym (ZP.*-identityʳ q)) (trans hr (ZP.*-comm (+ 2) r)) q⊥p
        q⊥M : Coprime q (+ 243 * (+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r)))))
        q⊥M = coprime-times {q} {+ 243} {+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r)))} q⊥243
          (coprime-times {q} {+ 4 * + 4} {(r * r * (r * r) * (r * r * (r * r)))} (coprime-times {q} {+ 4} {+ 4} q⊥4 q⊥4) (power⁸ {q} {r} q⊥r))
        q²⊥M : Coprime (q * q) (- (+ 243 * (+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r))))))
        q²⊥M = coprime-swap { - (+ 243 * (+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r)))))} {q * q}
          (coprime-neg {+ 243 * (+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r))))} {q * q}
            (coprime-swap {q * q} {+ 243 * (+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r))))} (square-left {q} q⊥M)))
        r≢0 : r ≢ + 0
        r≢0 = nonzero-factor {p} {r} (+ 2) p≢0 (trans hr (ZP.*-comm (+ 2) r))
        finish : Split (q * q) (- (+ 243 * (+ 4 * + 4 * (r * r * (r * r) * (r * r * (r * r)))))) → ⊥
        finish (P , R , P⊥R , hs , hp) = no-pair 2 r (pair P R q (+ 1) P⊥R hs (inj₁ refl) (trans hp (minus (r * r * (r * r) * (r * r * (r * r))))) (nonzero⁸ {r} r≢0))
          where
          minus : ∀ D → - (- (+ 243 * (+ 4 * + 4 * D))) ≡ + 1 * (+ 243 * (+ 4 * + 4 * D))
          minus D = solve (D ∷ [])

  -- coprime x, y are coprime to x + y
  sum-coprime : ∀ x y → Coprime x y → Coprime (x + y) (x * y)
  sum-coprime x y c = coprime-times {x + y} {x} {y}
    (coprime-swap {x} {x + y} (coprime-shift {x} {x + y} y (+ 1) (solve (x ∷ y ∷ [])) c))
    (coprime-swap {y} {x + y} (coprime-shift {y} {x + y} x (+ 1) (solve (x ∷ y ∷ [])) (coprime-swap {x} {y} c)))

  shape₁ : ∀ s a → + 3 * (s * s) + - a ≡ - a + + 3 * s * s
  shape₁ s a = solve (s ∷ a ∷ [])

  shape₂ : ∀ s a → + 3 * (s * s) + - a ≡ - a + s * s * + 3
  shape₂ s a = solve (s ∷ a ∷ [])

  multiple-of-three : ∀ x y z → z ≢ + 0 → Coprime x y → Multiple3 (x + y) →
    (x + y) * (x * x + - (x * y) + y * y) ≡ (z * z * (z * z)) → ⊥
  multiple-of-three x y z z≢0 x⊥y (s , hs) e = divide-z (three z)
    where
    m : ℤ
    m = + 3 * (s * s) + - (x * y)
    norm : x * x + - (x * y) + y * y ≡ + 3 * (+ 3 * (s * s) + - (x * y))
    norm = by1 (x + y + + 3 * s) hs (solve (x ∷ y ∷ s ∷ []))
    nine : (z * z * (z * z)) ≡ + 9 * (s * (+ 3 * (s * s) + - (x * y)))
    nine = by3 (- + 1) (+ 3 * (+ 3 * (s * s) + - (x * y))) (x + y) e hs norm (solve (x ∷ y ∷ z ∷ s ∷ []))
    s⊥xy : Coprime s (x * y)
    s⊥xy = coprime-factors {x + y} {x * y} {s} {x * y} (+ 3) (+ 1) (trans hs (ZP.*-comm (+ 3) s)) (sym (ZP.*-identityʳ (x * y))) (sum-coprime x y x⊥y)
    xy⊥3 : Coprime (x * y) (+ 3)
    xy⊥3 = coprime-swap {+ 3} {x * y} (coprime-factors {x + y} {x * y} {+ 3} {x * y} s (+ 1) hs (sym (ZP.*-identityʳ (x * y))) (sum-coprime x y x⊥y))
    -xy : ∀ {a} → Coprime a (x * y) → Coprime a (- (x * y))
    -xy {a} c = coprime-swap { - (x * y)} {a} (coprime-neg {x * y} {a} (coprime-swap {a} {x * y} c))
    s⊥m : Coprime s m
    s⊥m = coprime-shift {s} {m} (- (x * y)) (+ 3 * s) (shape₁ s (x * y)) (-xy {s} s⊥xy)
    m⊥3 : Coprime m (+ 3)
    m⊥3 = coprime-swap {+ 3} {m} (coprime-shift {+ 3} {m} (- (x * y)) (s * s) (shape₂ s (x * y)) (-xy {+ 3} (coprime-swap {x * y} {+ 3} xy⊥3)))
    divide-z : Multiple3 z ⊎ Coprime z (+ 3) → ⊥
    divide-z (inj₂ z⊥3) = not-multiple3 {(z * z * (z * z))} (+ 3 * (s * m) , trans nine (assoc (s * m)))
      (coprime-swap {+ 3} {(z * z * (z * z))} (coprime-times {+ 3} {z * z} {z * z} z² z²))
      where
      assoc : ∀ a → + 9 * a ≡ + 3 * (+ 3 * a)
      assoc a = solve (a ∷ [])
      z² : Coprime (+ 3) (z * z)
      z² = coprime-times {+ 3} {z} {z} (coprime-swap {z} {+ 3} z⊥3) (coprime-swap {z} {+ 3} z⊥3)
    divide-z (inj₁ (w , hw)) = divide-s (gauss m s (+ 9) (w * w * (w * w)) (coprime-times {m} {+ 3} {+ 3} m⊥3 m⊥3) (trans (ZP.*-comm m s) sm))
      where
      sm : s * m ≡ + 9 * (w * w * (w * w))
      sm = cancelZ {+ 9} (λ ()) (trans (sym nine) (trans (cong (λ z → (z * z * (z * z))) hw) (solve (w ∷ []))))
      w≢0 : w ≢ + 0
      w≢0 = nonzero-factor {z} {w} (+ 3) z≢0 (trans hw (ZP.*-comm (+ 3) w))
      divide-s : (Σ ℤ λ r → s ≡ + 9 * r) → ⊥
      divide-s (r , hr) = go (fourth-powers {r} {m} {w} w≢0 r⊥m rm)
        where
        r⊥m : Coprime r m
        r⊥m = coprime-factors {s} {m} {r} {m} (+ 9) (+ 1) (trans hr (ZP.*-comm (+ 9) r)) (sym (ZP.*-identityʳ m)) s⊥m
        rm : r * m ≡ (w * w * (w * w))
        rm = cancelZ {+ 9} (λ ()) (trans (sym (ZP.*-assoc (+ 9) r m)) (trans (cong (_* m) (sym hr)) sm))
        r≢0 : r ≢ + 0
        r≢0 = factor-nonzero {r} {m} {w} w≢0 rm
        -- 4N = (x + y)² + 3(x − y)²
        four : + 4 * (+ 3 * (s * s) + - (x * y)) ≡ (x + - y) * (x + - y) + + 243 * (r * r)
        four = cancelZ {+ 3} (λ ()) (by2 (- (+ 3 * (x + y + + 3 * s))) (+ 9 * (s + + 9 * r)) hs hr (solve (x ∷ y ∷ s ∷ r ∷ [])))
        go : FourthPowers r m w → ⊥
        go (p , q , inj₂ (_ , hm) , _) = r≢0 (squares-zero 242 1 4 r (x + - y) (q * q) (vanish m hm four))
          where
          vanish : ∀ m → m ≡ - (q * q * (q * q)) → + 4 * m ≡ (x + - y) * (x + - y) + + 243 * (r * r) →
            + 243 * (r * r) + + 1 * ((x + - y) * (x + - y)) + + 4 * ((q * q) * (q * q)) ≡ + 0
          vanish m h f = by2 (- + 1) (+ 4) f h (solve (m ∷ q ∷ x ∷ y ∷ r ∷ []))
        go (p , q , inj₁ (hr₁ , hm) , _) = norm-eight p q (x + - y) (root-nonzero {r} {p} r≢0 hr₁)
          (transport hr₁ hm r⊥m) (coprime-root {m} {q} {+ 3} hm m⊥3)
          (trans (cong (+ 4 *_) (sym hm)) (trans four (cong (λ a → (x + - y) * (x + - y) + + 243 * (a * a)) hr₁)))
          where
          transport : ∀ {a b a′ b′} → a ≡ a′ → b ≡ b′ → Coprime a b → Coprime a′ b′
          transport refl refl c = c

------------------------------------------------------------------------

no-cube-sum-fourth : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → Coprime x y → x * (x * x) + y * (y * y) ≡ (z * z * (z * z)) → ⊥
no-cube-sum-fourth x y z x≢0 y≢0 z≢0 x⊥y e = go (three (x + y))
  where
  factored : (x + y) * (x * x + - (x * y) + y * y) ≡ (z * z * (z * z))
  factored = by1 (+ 1) e (solve (x ∷ y ∷ z ∷ []))
  go : Multiple3 (x + y) ⊎ Coprime (x + y) (+ 3) → ⊥
  go (inj₁ m) = multiple-of-three x y z z≢0 x⊥y m factored
  go (inj₂ s⊥3) = signs (fourth-powers {x + y} {x * x + - (x * y) + y * y} {z} z≢0 s⊥N factored)
    where
    s⊥3xy : Coprime (x + y) (+ 3 * (x * y))
    s⊥3xy = coprime-times {x + y} {+ 3} {x * y} s⊥3 (sum-coprime x y x⊥y)
    s⊥N : Coprime (x + y) (x * x + - (x * y) + y * y)
    s⊥N = coprime-shift {x + y} {x * x + - (x * y) + y * y} (- (+ 3 * (x * y))) (x + y) (solve (x ∷ y ∷ []))
      (coprime-swap { - (+ 3 * (x * y))} {x + y} (coprime-neg {+ 3 * (x * y)} {x + y} (coprime-swap {x + y} {+ 3 * (x * y)} s⊥3xy)))
    s≢0 : x + y ≢ + 0
    s≢0 = factor-nonzero {x + y} {x * x + - (x * y) + y * y} {z} z≢0 factored
    signs : FourthPowers (x + y) (x * x + - (x * y) + y * y) z → ⊥
    signs (p , q , inj₁ (hs , hN) , _) = prime-to-three x y p q x≢0 y≢0 s⊥3 s⊥N (root-nonzero {x + y} {p} s≢0 hs) hs hN
    signs (p , q , inj₂ (_ , hN) , _) = s≢0 (squares-zero 0 3 4 (x + y) (x + - y) (q * q)
      (by1 (+ 4) hN (solve (x ∷ y ∷ q ∷ []))))
