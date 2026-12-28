{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- a³ + b³ = 2c³ has no solution in coprime odd integers with a ≠ b
--
-- With a = t + d and b = t − d the equation is t(t² + 3d²) = c³.
--
-- Theorem `no-cube-progression`: this has no solution with t coprime to 3d,
-- t odd, d even and d ≠ 0.  Proof by infinite descent on |t|.
--
--  1. t and t² + 3d² are coprime, so both are cubes, and `cube-parts` gives
--     t = u(u + 3v)(u − 3v) and d = 3v(u² − v²).
--  2. The three factors of t are pairwise coprime, so they are cubes
--     u = l³, u + 3v = m³, u − 3v = n³, and m³ + n³ = 2l³.
--  3. With m = t′ + d′ and n = t′ − d′ one gets t′(t′² + 3d′²) = l³ = u,
--     again a solution, and t = t′ · (t′² + 3d′²)(u² − 9v²).
------------------------------------------------------------------------
module NumberTheory.CubeProgression where

open import Data.Nat.Base as ℕ using (ℕ; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.CoprimeSquare using (sq-nat)
open import NumberTheory.IntegerResidues
open import NumberTheory.CoprimeFactors
open import NumberTheory.EisensteinPowers using (CubeParts; cube-parts)

record Progression (t d c : ℤ) : Set where
  constructor progression
  field
    t⊥d : Coprime t d
    t⊥3 : Coprime t (+ 3)
    odd : Odd t
    even : Even d
    nonzero : d ≢ + 0
    equation : t * (t * t + + 3 * (d * d)) ≡ c * (c * c)

private
  one≢0 : ∀ {x} → Odd x → x ≢ + 0
  one≢0 {x} o e = not-even-odd {x} (+ 0 , e) o

  right-odd : ∀ {x y} → Odd (x * y) → Odd y
  right-odd {x} {y} (k , e) = odd-factor {y} {x} (k , trans (ZP.*-comm y x) e)

  -- the parity of the second term of t² + 3d²
  even-second : ∀ t d → Odd t → Odd (t * t + + 3 * (d * d)) → Even d
  even-second t d (j , ht) (k , h) = go (parity d)
    where
    go : Even d ⊎ Odd d → Even d
    go (inj₁ e) = e
    go (inj₂ (l , hd)) = ⊥-elim (no-multiple (+ 2) (+ 1)
      (+ 2 * (j * j) + + 2 * j + + 6 * (l * l) + + 6 * l + + 2 + - k) step)
      where
      step : + 2 * (+ 2 * (j * j) + + 2 * j + + 6 * (l * l) + + 6 * l + + 2 + - k) ≡ + 1
      step = by3 (+ 1) (- (t + (+ 2 * j + + 1))) (- (+ 3 * (d + (+ 2 * l + + 1)))) h ht hd
        (solve (t ∷ d ∷ j ∷ k ∷ l ∷ []))

  odd-norm : ∀ t d → Odd t → Even d → Odd (t * t + + 3 * (d * d))
  odd-norm t d (j , ht) (l , hd) = + 2 * (j * j) + + 2 * j + + 6 * (l * l) ,
    by2 (t + (+ 2 * j + + 1)) (+ 3 * (d + + 2 * l)) ht hd (solve (t ∷ d ∷ j ∷ l ∷ []))

  at-least-three : ∀ t d → d ≢ + 0 → 2 ℕ.≤ ∣ t * t + + 3 * (d * d) ∣
  at-least-three t d d≢0 = subst (2 ℕ.≤_) (sym (cong ∣_∣ value)) (bound ∣ d ∣ (λ h → d≢0 (ZP.∣i∣≡0⇒i≡0 h)))
    where
    T = ∣ t ∣ ℕ.* ∣ t ∣
    value : t * t + + 3 * (d * d) ≡ + (T ℕ.+ 3 ℕ.* (∣ d ∣ ℕ.* ∣ d ∣))
    value = trans (cong₂ _+_ (sq-nat t) (trans (cong (+ 3 *_) (sq-nat d)) (sym (ZP.pos-* 3 (∣ d ∣ ℕ.* ∣ d ∣)))))
      (sym (ZP.pos-+ T (3 ℕ.* (∣ d ∣ ℕ.* ∣ d ∣))))
    bound : ∀ n → n ≢ 0 → 2 ℕ.≤ T ℕ.+ 3 ℕ.* (n ℕ.* n)
    bound ℕ.zero h = ⊥-elim (h refl)
    bound (ℕ.suc n) _ = NP.≤-trans (NP.≤-trans (s≤s (s≤s z≤n)) (NP.*-monoʳ-≤ 3 {1} {ℕ.suc n ℕ.* ℕ.suc n} (s≤s z≤n)))
      (NP.m≤n+m (3 ℕ.* (ℕ.suc n ℕ.* ℕ.suc n)) T)

  times-nonzero : ∀ a b → 2 ℕ.≤ ∣ a ∣ → b ≢ + 0 → 2 ℕ.≤ ∣ a * b ∣
  times-nonzero a b 2≤a b≢0 = subst (2 ℕ.≤_) (sym (ZP.abs-* a b))
    (NP.≤-trans 2≤a (NP.m≤m*n ∣ a ∣ ∣ b ∣ {{ℕ.≢-nonZero (λ h → b≢0 (ZP.∣i∣≡0⇒i≡0 h))}}))

------------------------------------------------------------------------
-- Steps 1 and 2

  Factored : ℤ → ℤ → Set
  Factored u v = CubeOf u × CubeOf (u + + 3 * v) × CubeOf (u + - (+ 3 * v)) ×
    Coprime (u + + 3 * v) (u + - (+ 3 * v)) × Odd (u + + 3 * v) × Odd (u + - (+ 3 * v))

  step₁ : ∀ {t d c} → Progression t d c → CubeOf t × CubeParts t d
  step₁ {t} {d} {c} (progression t⊥d t⊥3 ot ed d≢0 e) = go (cubes t N c t⊥N e)
    where
    N = t * t + + 3 * (d * d)
    t⊥N : Coprime t N
    t⊥N = coprime-shift {t} {N} (+ 3 * (d * d)) t (ZP.+-comm (t * t) (+ 3 * (d * d)))
      (coprime-times {t} {+ 3} {d * d} t⊥3 (coprime-times {t} {d} {d} t⊥d t⊥d))
    N⊥2t : Coprime N (+ 2 * t)
    N⊥2t = coprime-times {N} {+ 2} {t} (odd-coprime-2 {N} (odd-norm t d ot ed)) (coprime-swap {t} {N} t⊥N)
    go : CubeOf t × CubeOf N → CubeOf t × CubeParts t d
    go (ct , (s , h)) = ct , cube-parts t d s ot ed N⊥2t h

  step₂ : ∀ u v w → Odd (u * (u * u + - (+ 9 * (v * v)))) → Coprime u v → Coprime u (+ 3) →
    u * (u * u + - (+ 9 * (v * v))) ≡ w * (w * w) → Factored u v
  step₂ u v w ot u⊥v u⊥3 e = go (cubes u (M * N) w u⊥MN (trans (cong (u *_) MN) e))
    where
    M = u + + 3 * v
    N = u + - (+ 3 * v)
    MN : (u + + 3 * v) * (u + - (+ 3 * v)) ≡ u * u + - (+ 9 * (v * v))
    MN = solve (u ∷ v ∷ [])
    u⊥3v : Coprime u (+ 3 * v)
    u⊥3v = coprime-times {u} {+ 3} {v} u⊥3 u⊥v
    u⊥M : Coprime u M
    u⊥M = coprime-shift {u} {u + + 3 * v} (+ 3 * v) (+ 1) (solve (u ∷ v ∷ [])) u⊥3v
    u⊥N : Coprime u N
    u⊥N = shift u⊥3v
      where
      shift : Coprime u (+ 3 * v) → Coprime u (u + - (+ 3 * v))
      shift (s , t , h) = bezout (s + t) (- t) u (u + - (+ 3 * v))
        (by1 (+ 1) (bezout-eq s t u (+ 3 * v) h) (solve (u ∷ v ∷ s ∷ t ∷ [])))
    u⊥MN : Coprime u (M * N)
    u⊥MN = coprime-times {u} {M} {N} u⊥M u⊥N
    oddMN : Odd (M * N)
    oddMN = from (right-odd {u} {u * u + - (+ 9 * (v * v))} ot)
      where
      from : Odd (u * u + - (+ 9 * (v * v))) → Odd (M * N)
      from (k , h) = k , trans MN h
    oddM : Odd M
    oddM = odd-factor {M} {N} oddMN
    M⊥N : Coprime M N
    M⊥N = shift (coprime-times {M} {+ 2} {u} (odd-coprime-2 {M} oddM) (coprime-swap {u} {M} u⊥M))
      where
      shift : Coprime (u + + 3 * v) (+ 2 * u) → Coprime (u + + 3 * v) (u + - (+ 3 * v))
      shift (s , t , h) = bezout (s + t) t (u + + 3 * v) (u + - (+ 3 * v))
        (by1 (+ 1) (bezout-eq s t (u + + 3 * v) (+ 2 * u) h) (solve (u ∷ v ∷ s ∷ t ∷ [])))
    go : CubeOf u × CubeOf (M * N) → Factored u v
    go (cu , (x , h)) = add (cubes M N x M⊥N h)
      where
      add : CubeOf M × CubeOf N → Factored u v
      add (cM , cN) = cu , cM , cN , M⊥N , oddM , right-odd {M} {N} oddMN

------------------------------------------------------------------------
-- Step 3

  Halves : ℤ → ℤ → Set
  Halves m n = Σ ℤ λ t → Σ ℤ λ d → (m ≡ t + d) × (n ≡ t + - d)

  halves : ∀ m n → Odd m → Odd n → Halves m n
  halves m n (j , hm) (k , hn) = j + k + + 1 , j + - k ,
    trans hm (solve (j ∷ k ∷ [])) , trans hn (solve (j ∷ k ∷ []))

  odd-root : ∀ {a m} → Odd a → a ≡ m * (m * m) → Odd m
  odd-root {a} {m} (k , h) e = odd-factor {m} {m * m} (k , trans (sym e) h)

  next : ∀ {u v l m n t d} → Odd u → Coprime u (+ 3) → v ≢ + 0 →
    u ≡ l * (l * l) → u + + 3 * v ≡ m * (m * m) → u + - (+ 3 * v) ≡ n * (n * n) →
    m ≡ t + d → n ≡ t + - d → Coprime (u + + 3 * v) (u + - (+ 3 * v)) →
    Progression t d l × (u ≡ t * (t * t + + 3 * (d * d)))
  next {u} {v} {l} {m} {n} {t} {d} ou u⊥3 v≢0 hl hm hn em en M⊥N =
    progression t⊥d t⊥3 ot (even-second t d ot (right-odd {t} {t * t + + 3 * (d * d)} (odd-u ou))) d≢0 (trans (sym u≡) hl) , u≡
    where
    double : + 2 * u ≡ + 2 * (t * (t * t + + 3 * (d * d)))
    double = trans sum (trans (cong₂ (λ m n → m * (m * m) + n * (n * n)) em en) (solve (t ∷ d ∷ [])))
      where
      sum : + 2 * u ≡ m * (m * m) + n * (n * n)
      sum = by2 (+ 1) (+ 1) hm hn (solve (u ∷ v ∷ m ∷ n ∷ []))
    u≡ : u ≡ t * (t * t + + 3 * (d * d))
    u≡ = cancelZ {+ 2} (λ ()) double
    odd-u : Odd u → Odd (t * (t * t + + 3 * (d * d)))
    odd-u (k , h) = k , trans (sym u≡) h
    ot : Odd t
    ot = odd-factor {t} {t * t + + 3 * (d * d)} (odd-u ou)
    t⊥3 : Coprime t (+ 3)
    t⊥3 = coprime-factors {u} {+ 3} {t} {+ 3} (t * t + + 3 * (d * d)) (+ 1) u≡ refl u⊥3
    t⊥d : Coprime t d
    t⊥d = split (coprime-factors {u + + 3 * v} {u + - (+ 3 * v)} {m} {n} (m * m) (n * n) hm hn M⊥N)
      where
      split : Coprime m n → Coprime t d
      split (p , q , h) = bezout (p + q) (p + - q) t d
        (by3 (+ 1) (- p) (- q) (bezout-eq p q m n h) em en (solve (t ∷ d ∷ m ∷ n ∷ p ∷ q ∷ [])))
    d≢0 : d ≢ + 0
    d≢0 h = v≢0 (cancelZ {+ 6} (λ ()) (trans (trans diff (trans (cong₂ (λ m n → m * (m * m) + - (n * (n * n))) em en) zero-d)) (sym (ZP.*-zeroʳ (+ 6)))))
      where
      diff : + 6 * v ≡ m * (m * m) + - (n * (n * n))
      diff = by2 (+ 1) -[1+ 0 ] hm hn (solve (u ∷ v ∷ m ∷ n ∷ []))
      zero-d : (t + d) * ((t + d) * (t + d)) + - ((t + - d) * ((t + - d) * (t + - d))) ≡ + 0
      zero-d = by1 (+ 6 * (t * t) + + 2 * (d * d)) h (solve (t ∷ d ∷ []))

  Smaller : ℤ → Set
  Smaller t = Σ ℤ λ t′ → Σ ℤ λ d′ → Σ ℤ λ c′ → Progression t′ d′ c′ × ∣ t′ ∣ < ∣ t ∣

  regroup : ∀ {u t d} k → u ≡ t * (t * t + + 3 * (d * d)) → u * k ≡ (t * t + + 3 * (d * d)) * k * t
  regroup {u} {t} {d} k h = by1 k h (solve (u ∷ t ∷ d ∷ k ∷ []))

  step : ∀ {t d c} → Progression t d c → Smaller t
  step {t} {d} {c} s@(progression t⊥d t⊥3 ot ed d≢0 e) = go (step₁ s)
    where
    go : CubeOf t × CubeParts t d → Smaller t
    go ((w , hw) , u , v , ht , hd) = go₂ (step₂ u v w ot′ u⊥v u⊥3 (trans (sym ht) hw))
      where
      K = u * u + - (+ 9 * (v * v))
      ot′ : Odd (u * K)
      ot′ = shift ot
        where
        shift : Odd t → Odd (u * K)
        shift (k , h) = k , trans (sym ht) h
      ou : Odd u
      ou = odd-factor {u} {K} ot′
      u⊥3 : Coprime u (+ 3)
      u⊥3 = coprime-factors {t} {+ 3} {u} {+ 3} K (+ 1) ht refl t⊥3
      hd′ : d ≡ v * (+ 3 * (u * u + - (v * v)))
      hd′ = trans hd (solve (u ∷ v ∷ []))
      u⊥v : Coprime u v
      u⊥v = coprime-factors {t} {d} {u} {v} K (+ 3 * (u * u + - (v * v))) ht hd′ t⊥d
      v≢0 : v ≢ + 0
      v≢0 = nonzero-factor {d} {v} (+ 3 * (u * u + - (v * v))) d≢0 hd′
      go₂ : Factored u v → Smaller t
      go₂ ((l , hl) , (m , hm) , (n , hn) , M⊥N , oM , oN) =
        go₃ (halves m n (odd-root oM hm) (odd-root oN hn))
        where
        go₃ : Halves m n → Smaller t
        go₃ (t′ , d′ , em , en) = go₄ (next ou u⊥3 v≢0 hl hm hn em en M⊥N)
          where
          go₄ : Progression t′ d′ l × (u ≡ t′ * (t′ * t′ + + 3 * (d′ * d′))) → Smaller t
          go₄ (s′ , u≡) = t′ , d′ , l , s′ , smaller {t} {t′} ((t′ * t′ + + 3 * (d′ * d′)) * K)
            (times-nonzero (t′ * t′ + + 3 * (d′ * d′)) K (at-least-three t′ d′ (Progression.nonzero s′))
              (one≢0 (right-odd {u} {K} ot′)))
            (one≢0 (Progression.odd s′))
            (trans ht (regroup {u} {t′} {d′} K u≡))

no-cube-progression : ∀ t d c → Progression t d c → ⊥
no-cube-progression t d c = <-rec (λ n → ∀ t d c → ∣ t ∣ ≡ n → Progression t d c → ⊥) descend ∣ t ∣ t d c refl
  where
  descend : ∀ n → (∀ {m} → m < n → ∀ t d c → ∣ t ∣ ≡ m → Progression t d c → ⊥) →
            ∀ t d c → ∣ t ∣ ≡ n → Progression t d c → ⊥
  descend _ rec t d c refl s = go (step s)
    where
    go : Smaller t → ⊥
    go (t′ , d′ , c′ , s′ , lt) = rec lt t′ d′ c′ refl s′
