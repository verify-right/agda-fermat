{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- x⁴ − y⁴ = z³ has no solution in coprime integers with xyz ≠ 0
--
-- Theorem `no-fourth-minus-fourth`.  Proof.
--
--   x, y odd: with x = u + v, y = u − v and z = 2t one gets
--     uv(u² + v²) = t³ with pairwise coprime factors, so u = a³, v = b³,
--     u² + v² = c³ and (a²)³ + (b²)³ = c³, against
--     `FermatThree.fermat-three`.
--   x, y of opposite parity: x + y, x − y and x² + y² are pairwise coprime,
--     so x + y = a³, x − y = b³, x² + y² = c³ and (a²)³ + (b²)³ = 2c³,
--     against `CubeProgression.no-cube-progression`.
------------------------------------------------------------------------
module NumberTheory.FourthMinusFourth where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.IntegerResidues
open import NumberTheory.CoprimeFactors
open import NumberTheory.CubeProgression using (Progression; progression; no-cube-progression)
open import NumberTheory.FermatThree using (fermat-three)

private
  pow3 : ∀ x → CP.pow x 3 ≡ x * (x * x)
  pow3 x = cong (λ w → x * (x * w)) (ZP.*-identityʳ x)

  -- a³ = u, b³ = v and u² + v² = m c³
  sixth-powers : ∀ {a b u v w} → u ≡ a * (a * a) → v ≡ b * (b * b) → u * u + v * v ≡ w →
    a * a * (a * a * (a * a)) + b * b * (b * b * (b * b)) ≡ w
  sixth-powers {a} {b} {u} {v} {w} ha hb h =
    by3 (+ 1) (- (u + a * (a * a))) (- (v + b * (b * b))) h ha hb (solve (a ∷ b ∷ u ∷ v ∷ w ∷ []))

  cube-root-nonzero : ∀ {u a} → u ≢ + 0 → u ≡ a * (a * a) → a * a ≢ + 0
  cube-root-nonzero {u} {a} u≢0 h e = u≢0 (trans h (trans (cong (a *_) e) (ZP.*-zeroʳ a)))

  factor-pair : ∀ {A B C z} → Coprime A B → Coprime (A * B) C → (A * B) * C ≡ z * (z * z) →
    CubeOf A × CubeOf B × CubeOf C
  factor-pair {A} {B} {C} {z} A⊥B AB⊥C e = go (cubes (A * B) C z AB⊥C e)
    where
    go : CubeOf (A * B) × CubeOf C → CubeOf A × CubeOf B × CubeOf C
    go ((w , h) , cC) = go′ (cubes A B w A⊥B h)
      where
      go′ : CubeOf A × CubeOf B → CubeOf A × CubeOf B × CubeOf C
      go′ (cA , cB) = cA , cB , cC

  product-coprime : ∀ {A B C} → Coprime A C → Coprime B C → Coprime (A * B) C
  product-coprime {A} {B} {C} p q =
    coprime-swap {C} {A * B} (coprime-times {C} {A} {B} (coprime-swap {A} {C} p) (coprime-swap {B} {C} q))

------------------------------------------------------------------------
-- x and y odd

  both-odd : ∀ x y z → z ≢ + 0 → Coprime x y → Odd x → Odd y →
    x * x * (x * x) + - (y * y * (y * y)) ≡ z * (z * z) → ⊥
  both-odd x y z z≢0 cop (j , hx) (k , hy) e = go (parity z)
    where
    u = j + k + + 1
    v = j + - k
    xu : x ≡ (j + k + + 1) + (j + - k)
    xu = trans hx (solve (j ∷ k ∷ []))
    yu : y ≡ (j + k + + 1) + - (j + - k)
    yu = trans hy (solve (j ∷ k ∷ []))
    expand : ∀ u v → x ≡ u + v → y ≡ u + - v →
      x * x * (x * x) + - (y * y * (y * y)) ≡ + 8 * (u * v * (u * u + v * v))
    expand u v hu hv = trans (cong₂ (λ x y → x * x * (x * x) + - (y * y * (y * y))) hu hv) (solve (u ∷ v ∷ []))
    P : ℤ
    P = u * v * (u * u + v * v)
    eight : z * (z * z) ≡ + 8 * P
    eight = trans (sym e) (expand u v xu yu)
    u⊥v : Coprime u v
    u⊥v = halve u v cop xu yu
      where
      halve : ∀ u v → Coprime x y → x ≡ u + v → y ≡ u + - v → Coprime u v
      halve u v (s , t , c) hu hv = bezout (s + t) (s + - t) u v
        (by3 (+ 1) (- s) (- t) (bezout-eq s t x y c) hu hv (solve (x ∷ y ∷ u ∷ v ∷ s ∷ t ∷ [])))
    go : Even z ⊎ Odd z → ⊥
    go (inj₂ (l , hz)) = odd-cube P eight
      where
      odd-cube : ∀ P → z * (z * z) ≡ + 8 * P → ⊥
      odd-cube P h = no-multiple (+ 2) (+ 1) (+ 4 * P + - (+ 4 * (l * l * l) + + 6 * (l * l) + + 3 * l))
        (by2 -[1+ 0 ] (z * z + z * (+ 2 * l + + 1) + (+ 2 * l + + 1) * (+ 2 * l + + 1)) h hz (solve (z ∷ l ∷ P ∷ [])))
    go (inj₁ (t , hz)) = finish u v u⊥v (cancelZ {+ 8} (λ ()) (cube P eight))
      where
      cube : ∀ P → z * (z * z) ≡ + 8 * P → + 8 * P ≡ + 8 * (t * (t * t))
      cube P h = by2 -[1+ 0 ] (z * z + z * (+ 2 * t) + + 4 * (t * t)) h hz (solve (z ∷ t ∷ P ∷ []))
      t≢0 : t ≢ + 0
      t≢0 = nonzero-factor {z} {t} (+ 2) z≢0 (trans hz (ZP.*-comm (+ 2) t))
      finish : ∀ u v → Coprime u v → u * v * (u * u + v * v) ≡ t * (t * t) → ⊥
      finish u v u⊥v h = last (factor-pair {u} {v} {u * u + v * v} {t} u⊥v (product-coprime {u} {v} {u * u + v * v} u⊥C v⊥C) h)
        where
        v⊥u : Coprime v u
        v⊥u = coprime-swap {u} {v} u⊥v
        u⊥C : Coprime u (u * u + v * v)
        u⊥C = coprime-shift {u} {u * u + v * v} (v * v) u (ZP.+-comm (u * u) (v * v)) (coprime-times {u} {v} {v} u⊥v u⊥v)
        v⊥C : Coprime v (u * u + v * v)
        v⊥C = coprime-shift {v} {u * u + v * v} (u * u) v refl (coprime-times {v} {u} {u} v⊥u v⊥u)
        t³≢0 : t * (t * t) ≢ + 0
        t³≢0 = nonzero-product t≢0 (nonzero-product t≢0 t≢0)
        u≢0 : u ≢ + 0
        u≢0 = nonzero-factor {t * (t * t)} {u} (v * (u * u + v * v)) t³≢0 (trans (sym h) (ZP.*-assoc u v (u * u + v * v)))
        v≢0 : v ≢ + 0
        v≢0 = nonzero-factor {t * (t * t)} {v} (u * (u * u + v * v)) t³≢0 (trans (sym h) (solve (u ∷ v ∷ [])))
        C≢0 : u * u + v * v ≢ + 0
        C≢0 = nonzero-factor {t * (t * t)} {u * u + v * v} (u * v) t³≢0 (trans (sym h) (ZP.*-comm (u * v) (u * u + v * v)))
        last : CubeOf u × CubeOf v × CubeOf (u * u + v * v) → ⊥
        last ((a , ha) , (b , hb) , (c , hc)) = fermat-three (a * a) (b * b) c
          (cube-root-nonzero {u} {a} u≢0 ha) (cube-root-nonzero {v} {b} v≢0 hb)
          (λ c0 → cube-root-nonzero {u * u + v * v} {c} C≢0 hc (cong₂ _*_ c0 c0))
          (trans (cong₂ _+_ (pow3 (a * a)) (pow3 (b * b))) (trans (sixth-powers {a} {b} {u} {v} ha hb hc) (sym (pow3 c))))

------------------------------------------------------------------------
-- x and y of opposite parity

  -- a² + b² = 2t with a, b odd and coprime
  half-sum : ∀ a b c → Coprime a b → Odd a → Odd b → a * a ≢ b * b →
    a * a * (a * a * (a * a)) + b * b * (b * b * (b * b)) ≡ + 2 * (c * (c * c)) → ⊥
  half-sum a b c cop oa ob a²≢b² e = go (odd-square oa) (odd-square ob)
    where
    go : (Σ ℤ λ k → a * a ≡ + 8 * k + + 1) → (Σ ℤ λ k → b * b ≡ + 8 * k + + 1) → ⊥
    go (k , hk) (l , hl) = finish (+ 4 * (k + l) + + 1) (+ 4 * (k + - l))
        (trans hk (solve (k ∷ l ∷ []))) (trans hl (solve (k ∷ l ∷ [])))
        (+ 2 * (k + l) , solve (k ∷ l ∷ [])) (+ 2 * (k + - l) , solve (k ∷ l ∷ []))
      where
      finish : ∀ t d → a * a ≡ t + d → b * b ≡ t + - d → Odd t → Even d → ⊥
      finish t d ha hb ot ed = no-cube-progression t d c (progression t⊥d (t⊥3 (three t)) ot ed d≢0 equation)
        where
        d≢0 : d ≢ + 0
        d≢0 h = a²≢b² (by3 (+ 1) -[1+ 0 ] (+ 2) ha hb h (solve (a ∷ b ∷ t ∷ d ∷ [])))
        t⊥d : Coprime t d
        t⊥d = half (square-coprime {a} {b} cop)
          where
          half : Coprime (a * a) (b * b) → Coprime t d
          half (p , q , h) = bezout (p + q) (p + - q) t d
            (by3 (+ 1) (- p) (- q) (bezout-eq p q (a * a) (b * b) h) ha hb (solve (a ∷ b ∷ t ∷ d ∷ p ∷ q ∷ [])))
        equation : t * (t * t + + 3 * (d * d)) ≡ c * (c * c)
        equation = cancelZ {+ 2} (λ ()) (trans (sym (trans (cong₂ (λ A B → A * (A * A) + B * (B * B)) ha hb) (solve (t ∷ d ∷ [])))) e)
        t⊥3 : Multiple3 t ⊎ Coprime t (+ 3) → Coprime t (+ 3)
        t⊥3 (inj₂ h) = h
        t⊥3 (inj₁ (m , hm)) = ⊥-elim (sum (three a) (three b))
          where
          sum-ab : a * a + b * b ≡ + 3 * (+ 2 * m)
          sum-ab = by3 (+ 1) (+ 1) (+ 2) ha hb hm (solve (a ∷ b ∷ t ∷ d ∷ m ∷ []))
          sum : Multiple3 a ⊎ Coprime a (+ 3) → Multiple3 b ⊎ Coprime b (+ 3) → ⊥
          sum (inj₂ ca) _ = no-three a b (+ 2 * m) ca sum-ab
          sum (inj₁ _) (inj₂ cb) = no-three b a (+ 2 * m) cb (trans (ZP.+-comm (b * b) (a * a)) sum-ab)
          sum (inj₁ (p , hp)) (inj₁ (q , hq)) = not-multiple3 {a} (p , hp)
            (coprime-factors {a} {b} {a} {+ 3} (+ 1) q (sym (ZP.*-identityʳ a)) hq cop)

  odd-cube-root : ∀ {A a} → Odd A → A ≡ a * (a * a) → Odd a
  odd-cube-root {A} {a} (k , h) e = odd-factor {a} {a * a} (k , trans (sym e) h)

  opposite : ∀ x y z → x ≢ + 0 → y ≢ + 0 → Coprime x y → Odd (x + y) →
    x * x * (x * x) + - (y * y * (y * y)) ≡ z * (z * z) → ⊥
  opposite x y z x≢0 y≢0 cop oA e = go (factor-pair {A} {B} {C} {z} A⊥B (product-coprime {A} {B} {C} A⊥C B⊥C) (trans expand e))
    where
    A = x + y
    B = x + - y
    C = x * x + y * y
    expand : (x + y) * (x + - y) * (x * x + y * y) ≡ x * x * (x * x) + - (y * y * (y * y))
    expand = solve (x ∷ y ∷ [])
    oB : Odd B
    oB = shift oA
      where
      shift : Odd (x + y) → Odd (x + - y)
      shift (k , h) = k + - y , by1 (+ 1) h (solve (x ∷ y ∷ k ∷ []))
    y⊥x : Coprime y x
    y⊥x = coprime-swap {x} {y} cop
    A⊥y : Coprime A y
    A⊥y = coprime-swap {y} {A} (coprime-shift {y} {x + y} x (+ 1) (solve (x ∷ y ∷ [])) y⊥x)
    B⊥y : Coprime B y
    B⊥y = coprime-swap {y} {B} (coprime-shift {y} {x + - y} x -[1+ 0 ] (solve (x ∷ y ∷ [])) y⊥x)
    A⊥2y : Coprime A (+ 2 * y)
    A⊥2y = coprime-times {A} {+ 2} {y} (odd-coprime-2 {A} oA) A⊥y
    B⊥2y : Coprime B (+ 2 * y)
    B⊥2y = coprime-times {B} {+ 2} {y} (odd-coprime-2 {B} oB) B⊥y
    A⊥B : Coprime A B
    A⊥B = shift A⊥2y
      where
      shift : Coprime (x + y) (+ 2 * y) → Coprime (x + y) (x + - y)
      shift (s , t , h) = bezout (s + t) (- t) (x + y) (x + - y)
        (by1 (+ 1) (bezout-eq s t (x + y) (+ 2 * y) h) (solve (x ∷ y ∷ s ∷ t ∷ [])))
    A⊥C : Coprime A C
    A⊥C = coprime-shift {x + y} {x * x + y * y} (+ 2 * y * y) (x + - y) (solve (x ∷ y ∷ []))
      (coprime-times {A} {+ 2 * y} {y} A⊥2y A⊥y)
    B⊥C : Coprime B C
    B⊥C = coprime-shift {x + - y} {x * x + y * y} (+ 2 * y * y) (x + y) (solve (x ∷ y ∷ []))
      (coprime-times {B} {+ 2 * y} {y} B⊥2y B⊥y)
    go : CubeOf A × CubeOf B × CubeOf C → ⊥
    go ((a , ha) , (b , hb) , (c , hc)) = half-sum a b c
        (coprime-factors {A} {B} {a} {b} (a * a) (b * b) ha hb A⊥B)
        (odd-cube-root {A} {a} oA ha) (odd-cube-root {B} {b} oB hb) a²≢b²
        (sixth-powers {a} {b} {A} {B} ha hb (sum hc))
      where
      sum : x * x + y * y ≡ c * (c * c) → (x + y) * (x + y) + (x + - y) * (x + - y) ≡ + 2 * (c * (c * c))
      sum h = by1 (+ 2) h (solve (x ∷ y ∷ c ∷ []))
      a²≢b² : a * a ≢ b * b
      a²≢b² h = nonzero-product x≢0 y≢0 (cancelZ {+ 4} (λ ()) four)
        where
        squares : (x + y) * (x + y) ≡ (x + - y) * (x + - y)
        squares = trans (square-of {A} {a} ha) (trans (cong (λ w → w * (w * w)) h) (sym (square-of {B} {b} hb)))
          where
          square-of : ∀ {u a} → u ≡ a * (a * a) → u * u ≡ a * a * (a * a * (a * a))
          square-of {u} {a} e = by1 (u + a * (a * a)) e (solve (u ∷ a ∷ []))
        four : + 4 * (x * y) ≡ + 4 * + 0
        four = by1 (+ 1) squares (solve (x ∷ y ∷ []))

no-fourth-minus-fourth : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → Coprime x y →
  x * x * (x * x) + - (y * y * (y * y)) ≡ z * (z * z) → ⊥
no-fourth-minus-fourth x y z x≢0 y≢0 z≢0 cop e = go (parity x) (parity y)
  where
  go : Even x ⊎ Odd x → Even y ⊎ Odd y → ⊥
  go (inj₁ ex) (inj₁ ey) = both-even {x} {y} cop ex ey
  go (inj₂ ox) (inj₂ oy) = both-odd x y z z≢0 cop ox oy e
  go (inj₁ (j , hx)) (inj₂ (k , hy)) = opposite x y z x≢0 y≢0 cop
    (j + k , by2 (+ 1) (+ 1) hx hy (solve (x ∷ y ∷ j ∷ k ∷ []))) e
  go (inj₂ (j , hx)) (inj₁ (k , hy)) = opposite x y z x≢0 y≢0 cop
    (j + k , by2 (+ 1) (+ 1) hx hy (solve (x ∷ y ∷ j ∷ k ∷ []))) e
