{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Coprime X, Y with X + Y a square and XY = ±243·4ᵏ·t⁸
--
-- Theorem `no-pair`: there are none with t ≠ 0.
--
-- Proof by infinite descent on 4t⁸ + k.  3 divides exactly one of X and Y,
-- say Y; modulo 3 the other one, X, is then positive.  Let X + Y = w².
--
--  * X odd (`odd-first`): X = c⁸ and Y = ±243·4ᵏ·d⁸ with t⁸ = c⁸d⁸.  If
--    k = 0 and d is odd, this is impossible modulo 32.  Otherwise 4 ∣ Y, and
--    (c⁴ − w)/2, (c⁴ + w)/2 are coprime with sum (c²)² and product −Y/4.
--    For k = 0 and d = 2d′ the product is ∓243·4³·d′⁸.
--  * X even (`even-first`): X = 4ᵏc⁸ and Y = ±243d⁸ with d odd.  Modulo 8,
--    k = 1 and Y = −243d⁸.  Then 2c⁴ − w, 2c⁴ + w are coprime with sum
--    (2c²)² and product 243d⁸.
------------------------------------------------------------------------
module NumberTheory.EighthPowerDescent where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.IntegerResidues
open import NumberTheory.CoprimeFactors

Sign : ℤ → Set
Sign ε = (ε ≡ + 1) ⊎ (ε ≡ -[1+ 0 ])

-- 2ᵏ
two : ℕ → ℤ
two zero = + 1
two (suc k) = + 2 * two k

record Pair (k : ℕ) (t : ℤ) : Set where
  constructor pair
  field
    X Y w ε : ℤ
    X⊥Y : Coprime X Y
    sum : X + Y ≡ w * w
    sign : Sign ε
    product : X * Y ≡ ε * (+ 243 * (two k * two k * (t * t * (t * t) * (t * t * (t * t)))))
    nonzero : (t * t * (t * t) * (t * t * (t * t))) ≢ + 0

private
  fourth : ∀ c → c * (c * (c * c)) ≡ c * c * (c * c)
  fourth c = solve (c ∷ [])

  two≢0 : ∀ k → two k ≢ + 0
  two≢0 zero ()
  two≢0 (suc k) = nonzero-product {+ 2} {two k} (λ ()) (two≢0 k)

  odd-coprime-two : ∀ {x} → Odd x → ∀ k → Coprime x (two k)
  odd-coprime-two {x} o zero = bezout (+ 0) (+ 1) x (+ 1) (solve (x ∷ []))
  odd-coprime-two {x} o (suc k) = coprime-times {x} {+ 2} {two k} (odd-coprime-2 {x} o) (odd-coprime-two {x} o k)

  coprime-243 : ∀ {x} → Coprime x (+ 3) → Coprime x (+ 243)
  coprime-243 {x} c = coprime-times {x} {+ 3} {+ 81} c (coprime-times {x} {+ 9} {+ 9} nine nine)
    where
    nine : Coprime x (+ 9)
    nine = coprime-times {x} {+ 3} {+ 3} c c

  sign-square : ∀ {ε} → Sign ε → ε * ε ≡ + 1
  sign-square (inj₁ refl) = refl
  sign-square (inj₂ refl) = refl

  sign-neg : ∀ {ε} → Sign ε → Sign (- ε)
  sign-neg (inj₁ refl) = inj₂ refl
  sign-neg (inj₂ refl) = inj₁ refl

  Eighth : ℤ → Set
  Eighth a = Σ ℤ λ d → Σ ℤ λ σ → Sign σ × (a ≡ σ * (d * d * (d * d) * (d * d * (d * d))))

  -- coprime factors of ±t⁸
  eighths : ∀ a b t ε → Coprime a b → Sign ε → a * b ≡ ε * (t * t * (t * t) * (t * t * (t * t))) → Eighth a × Eighth b
  eighths a b t ε cop sg h = one a b cop h , one b a (coprime-swap {a} {b} cop) (trans (ZP.*-comm b a) h)
    where
    P : ℤ → Set
    P x = (x ≡ (t * t * (t * t) * (t * t * (t * t)))) ⊎ (x ≡ - (t * t * (t * t) * (t * t * (t * t))))
    signed : ∀ {ε} T → Sign ε → (ε * T ≡ T) ⊎ (ε * T ≡ - T)
    signed T (inj₁ refl) = inj₁ (solve (T ∷ []))
    signed T (inj₂ refl) = inj₂ (solve (T ∷ []))
    either : ∀ {x} → x ≡ ε * (t * t * (t * t) * (t * t * (t * t))) → P x
    either {x} h = go (signed (t * t * (t * t) * (t * t * (t * t))) sg)
      where
      go : (ε * (t * t * (t * t) * (t * t * (t * t))) ≡ (t * t * (t * t) * (t * t * (t * t)))) ⊎ (ε * (t * t * (t * t) * (t * t * (t * t))) ≡ - (t * t * (t * t) * (t * t * (t * t)))) → P x
      go (inj₁ e) = inj₁ (trans h e)
      go (inj₂ e) = inj₂ (trans h e)
    pos : ∀ D → D ≡ + 1 * D
    pos D = solve (D ∷ [])
    neg : ∀ D → - D ≡ -[1+ 0 ] * D
    neg D = solve (D ∷ [])
    one : ∀ a b → Coprime a b → a * b ≡ ε * (t * t * (t * t) * (t * t * (t * t))) → Eighth a
    one a b cop h = go (eighth-power {a} {b} {t} cop (either h))
      where
      go : (Σ ℤ λ d → (a ≡ (d * d * (d * d) * (d * d * (d * d)))) ⊎ (a ≡ - (d * d * (d * d) * (d * d * (d * d))))) → Eighth a
      go (d , inj₁ e) = d , + 1 , inj₁ refl , trans e (pos (d * d * (d * d) * (d * d * (d * d))))
      go (d , inj₂ e) = d , -[1+ 0 ] , inj₂ refl , trans e (neg (d * d * (d * d) * (d * d * (d * d))))

  -- X = −a² with 3 ∤ X is impossible
  not-negative : ∀ X a w m → Coprime X (+ 3) → X ≡ - (a * a) → X + + 243 * m ≡ w * w → ⊥
  not-negative X a w m X⊥3 h e = no-three a w (+ 81 * m)
    (coprime-factors {X} {+ 3} {a} {+ 3} (- a) (+ 1) (trans h (solve (a ∷ []))) refl X⊥3)
    (by2 -[1+ 0 ] (+ 1) e h (solve (X ∷ a ∷ w ∷ m ∷ [])))

------------------------------------------------------------------------
-- Residues

  even-square : ∀ {w m} → w ≡ + 2 * m → w * w ≡ + 4 * (m * m)
  even-square {w} {m} h = by1 (w + + 2 * m) h (solve (w ∷ m ∷ []))

  -- C + 243D ≡ 20 and C − 243D ≡ 14 (mod 32) are not squares
  residue-plus : ∀ C D w i j → C ≡ + 32 * i + + 1 → D ≡ + 32 * j + + 1 → C + + 243 * D ≡ w * w → ⊥
  residue-plus C D w i j hC hD e = go (parity w)
    where
    value : w * w ≡ + 32 * (i + + 243 * j) + + 244
    value = by3 -[1+ 0 ] (+ 1) (+ 243) e hC hD (solve (C ∷ D ∷ w ∷ i ∷ j ∷ []))
    go : Even w ⊎ Odd w → ⊥
    go (inj₂ ow) = go′ (odd-square ow)
      where
      go′ : (Σ ℤ λ l → w * w ≡ + 8 * l + + 1) → ⊥
      go′ (l , hl) = no-multiple (+ 8) (+ 243) (l + - (+ 4 * (i + + 243 * j)))
        (by2 (+ 1) -[1+ 0 ] value hl (solve (w ∷ i ∷ j ∷ l ∷ [])))
    go (inj₁ (m , hm)) = go′ (parity m)
      where
      m² : m * m ≡ + 8 * (i + + 243 * j) + + 61
      m² = cancelZ {+ 4} (λ ()) (trans (sym (even-square hm)) (trans value (solve (i ∷ j ∷ []))))
      go′ : Even m ⊎ Odd m → ⊥
      go′ (inj₁ (n , hn)) = no-multiple (+ 4) (+ 61) (n * n + - (+ 2 * (i + + 243 * j)))
        (by2 (+ 1) -[1+ 0 ] m² (even-square hn) (solve (m ∷ n ∷ i ∷ j ∷ [])))
      go′ (inj₂ om) = go″ (odd-square om)
        where
        go″ : (Σ ℤ λ l → m * m ≡ + 8 * l + + 1) → ⊥
        go″ (l , hl) = no-multiple (+ 8) (+ 60) (l + - (i + + 243 * j))
          (by2 (+ 1) -[1+ 0 ] m² hl (solve (m ∷ i ∷ j ∷ l ∷ [])))

  residue-minus : ∀ C D w i j → C ≡ + 32 * i + + 1 → D ≡ + 32 * j + + 1 → C + - (+ 243 * D) ≡ w * w → ⊥
  residue-minus C D w i j hC hD e = go (parity w)
    where
    value : w * w ≡ + 32 * (i + - (+ 243 * j)) + - + 242
    value = by3 -[1+ 0 ] (+ 1) (- + 243) e hC hD (solve (C ∷ D ∷ w ∷ i ∷ j ∷ []))
    go : Even w ⊎ Odd w → ⊥
    go (inj₂ ow) = go′ (odd-square ow)
      where
      go′ : (Σ ℤ λ l → w * w ≡ + 8 * l + + 1) → ⊥
      go′ (l , hl) = no-multiple (+ 8) (- + 243) (l + - (+ 4 * (i + - (+ 243 * j))))
        (by2 (+ 1) -[1+ 0 ] value hl (solve (w ∷ i ∷ j ∷ l ∷ [])))
    go (inj₁ (m , hm)) = no-multiple (+ 4) (- + 242) (m * m + - (+ 8 * (i + - (+ 243 * j))))
      (by2 (+ 1) -[1+ 0 ] value (even-square hm) (solve (w ∷ m ∷ i ∷ j ∷ [])))

------------------------------------------------------------------------
-- The new pair

-- S² + 4M = w² with S odd and coprime to M: P = (S − w)/2, R = (S + w)/2
Split : ℤ → ℤ → Set
Split S M = Σ ℤ λ P → Σ ℤ λ R → Coprime P R × (P + R ≡ S) × (P * R ≡ - M)

split : ∀ S M w → Odd S → Coprime S M → S * S + + 4 * M ≡ w * w → Split S M
split S M w (i , hS) S⊥M e = go (parity w)
  where
  S²odd : S * S ≡ + 2 * (+ 2 * (i * i) + + 2 * i) + + 1
  S²odd = by1 (S + (+ 2 * i + + 1)) hS (solve (S ∷ i ∷ []))
  go : Even w ⊎ Odd w → Split S M
  go (inj₁ (m , hm)) = ⊥-elim (no-multiple (+ 2) (+ 1) (+ 2 * (m * m) + - (+ 2 * M) + - (+ 2 * (i * i) + + 2 * i))
    (by3 -[1+ 0 ] (+ 1) (+ 1) (even-square hm) S²odd (sym e) (solve (S ∷ M ∷ w ∷ m ∷ i ∷ []))))
  go (inj₂ (j , hw)) = P , R , coprime-sum-product {P} {R} (transport P+R PR S⊥M) , P+R , PR
    where
    P = i + - j
    R = i + j + + 1
    P+R : (i + - j) + (i + j + + 1) ≡ S
    P+R = by1 -[1+ 0 ] hS (solve (S ∷ i ∷ j ∷ []))
    PR : (i + - j) * (i + j + + 1) ≡ - M
    PR = cancelZ {+ 4} (λ ()) four
      where
      four : + 4 * ((i + - j) * (i + j + + 1)) ≡ + 4 * - M
      four = by3 (- (S + (+ 2 * i + + 1))) (w + (+ 2 * j + + 1)) (+ 1) hS hw e (solve (S ∷ M ∷ w ∷ i ∷ j ∷ []))
    transport : ∀ {x y} → x ≡ S → y ≡ - M → Coprime S M → Coprime x y
    transport refl refl c = coprime-swap { - M} {S} (coprime-neg {M} {S} (coprime-swap {S} {M} c))

------------------------------------------------------------------------
-- The measure

private
  measure : ℕ → ℤ → ℕ
  measure k t = 4 ℕ.* ∣ (t * t * (t * t) * (t * t * (t * t))) ∣ ℕ.+ k

  Smaller : ℕ → ℤ → Set
  Smaller k t = Σ ℕ λ k′ → Σ ℤ λ t′ → Pair k′ t′ × measure k′ t′ < measure k t

  factor-≤ : ∀ {E K D} → E ≢ + 0 → E ≡ K * D → ∣ D ∣ ℕ.≤ ∣ E ∣
  factor-≤ {E} {K} {D} E≢0 h = subst (∣ D ∣ ℕ.≤_) (sym (trans (cong ∣_∣ h) (ZP.abs-* K D)))
    (NP.m≤n*m ∣ D ∣ ∣ K ∣ {{ℕ.≢-nonZero (λ z → nonzero-factor {E} {K} D E≢0 h (ZP.∣i∣≡0⇒i≡0 z))}})

  right-nonzero : ∀ {E K D} → E ≢ + 0 → E ≡ K * D → D ≢ + 0
  right-nonzero {E} {K} {D} E≢0 h = nonzero-factor {E} {D} K E≢0 (trans h (ZP.*-comm K D))

  cofactor-value : ∀ {A B σ D ε E} → Sign ε → B ≡ σ * D → A * B ≡ ε * E → E ≡ (ε * A * σ) * D
  cofactor-value {A} {B} {σ} {D} {ε} {E} sg hB h =
    by3 (- E) (ε * A) (- ε) (sign-square sg) hB h (solve (A ∷ B ∷ σ ∷ D ∷ ε ∷ E ∷ []))

------------------------------------------------------------------------
-- X odd

  odd-first : ∀ k t X Y₁ w ε → Coprime X (+ 243 * Y₁) → Coprime X (+ 3) → Odd X → Sign ε →
    X + + 243 * Y₁ ≡ w * w → X * Y₁ ≡ ε * (two k * two k * (t * t * (t * t) * (t * t * (t * t)))) → (t * t * (t * t) * (t * t * (t * t))) ≢ + 0 → Smaller k t
  odd-first k t X Y₁ w ε X⊥Y X⊥3 oX sε hw prod E≢0 =
    go (gauss X Y₁ (two k * two k) (ε * (t * t * (t * t) * (t * t * (t * t)))) X⊥q (trans prod (swap ε (two k) (t * t * (t * t) * (t * t * (t * t))))))
    where
    swap : ∀ ε r E → ε * (r * r * E) ≡ r * r * (ε * E)
    swap ε r E = solve (ε ∷ r ∷ E ∷ [])
    X⊥q : Coprime X (two k * two k)
    X⊥q = coprime-times {X} {two k} {two k} (odd-coprime-two {X} oX k) (odd-coprime-two {X} oX k)
    go : (Σ ℤ λ q → Y₁ ≡ two k * two k * q) → Smaller k t
    go (Y₂ , hY) = go₂ (eighths X Y₂ t ε X⊥Y₂ sε XY₂)
      where
      Y-factor : ∀ r → Y₁ ≡ r * r * Y₂ → + 243 * Y₁ ≡ Y₂ * (+ 243 * (r * r))
      Y-factor r h = by1 (+ 243) h (solve (Y₁ ∷ r ∷ Y₂ ∷ []))
      X⊥Y₂ : Coprime X Y₂
      X⊥Y₂ = coprime-factors {X} {+ 243 * Y₁} {X} {Y₂} (+ 1) (+ 243 * (two k * two k)) (sym (ZP.*-identityʳ X)) (Y-factor (two k) hY) X⊥Y
      XY₂ : X * Y₂ ≡ ε * (t * t * (t * t) * (t * t * (t * t)))
      XY₂ = cancelZ {two k * two k} (nonzero-product (two≢0 k) (two≢0 k)) (cancel (two k) (t * t * (t * t) * (t * t * (t * t))) hY prod)
        where
        cancel : ∀ r E → Y₁ ≡ r * r * Y₂ → X * Y₁ ≡ ε * (r * r * E) → r * r * (X * Y₂) ≡ r * r * (ε * E)
        cancel r E h p = by2 (- X) (+ 1) h p (solve (X ∷ Y₁ ∷ Y₂ ∷ r ∷ E ∷ ε ∷ []))
      go₂ : Eighth X × Eighth Y₂ → Smaller k t
      go₂ ((c , _ , inj₂ refl , hX) , _) = ⊥-elim (not-negative X (c * c * (c * c)) w Y₁ X⊥3 (trans hX (solve (c ∷ []))) hw)
      go₂ ((c , _ , inj₁ refl , hX) , (d , τ , sτ , hY₂)) = go₃ k refl
        where
        E = (t * t * (t * t) * (t * t * (t * t)))
        S = (c * c * (c * c))
        XS : X ≡ (c * c * (c * c)) * (c * c * (c * c))
        XS = trans hX (solve (c ∷ []))
        oS : Odd S
        oS = odd-factor {S} {S} (transport oX)
          where
          transport : Odd X → Odd (S * S)
          transport (i , h) = i , trans (sym XS) h
        value : E ≡ (ε * X * τ) * (d * d * (d * d) * (d * d * (d * d)))
        value = cofactor-value {X} {Y₂} {τ} {(d * d * (d * d) * (d * d * (d * d)))} {ε} {E} sε hY₂ XY₂
        S⊥M : ∀ M → + 243 * Y₁ ≡ M * + 4 → Coprime S M
        S⊥M M h = coprime-factors {X} {+ 243 * Y₁} {S} {M} S (+ 4) XS h X⊥Y
        square : ∀ M → + 243 * Y₁ ≡ M * + 4 → S * S + + 4 * M ≡ w * w
        square M h = trans (cong₂ _+_ (sym XS) (trans (ZP.*-comm (+ 4) M) (sym h))) hw
        c²² : (c * c * (c * c)) ≡ (c * c) * (c * c)
        c²² = refl
        go₃ : ∀ k′ → k ≡ k′ → Smaller k t
        go₃ (suc k′) refl = finish (split S M w oS (S⊥M M M4) (square M M4))
          where
          M = + 243 * (two k′ * two k′ * (τ * (d * d * (d * d) * (d * d * (d * d)))))
          M4 : + 243 * Y₁ ≡ M * + 4
          M4 = trans (cong (+ 243 *_) (trans hY (cong (λ y → (+ 2 * two k′) * (+ 2 * two k′) * y) hY₂))) (four (two k′) (τ * (d * d * (d * d) * (d * d * (d * d)))))
            where
            four : ∀ r D → + 243 * ((+ 2 * r) * (+ 2 * r) * D) ≡ + 243 * (r * r * D) * + 4
            four r D = solve (r ∷ D ∷ [])
          finish : Split S M → Smaller (suc k′) t
          finish (P , R , P⊥R , s , p) = k′ , d ,
            pair P R (c * c) (- τ) P⊥R s (sign-neg {τ} sτ) (trans p (neg (two k′) (d * d * (d * d) * (d * d * (d * d))))) (right-nonzero {E} {ε * X * τ} {(d * d * (d * d) * (d * d * (d * d)))} E≢0 value) ,
            NP.<-≤-trans (NP.+-monoʳ-< (4 ℕ.* ∣ (d * d * (d * d) * (d * d * (d * d))) ∣) (NP.n<1+n k′))
              (NP.+-monoˡ-≤ (suc k′) (NP.*-monoʳ-≤ 4 (factor-≤ {E} {ε * X * τ} {(d * d * (d * d) * (d * d * (d * d)))} E≢0 value)))
            where
            neg : ∀ r D → - (+ 243 * (r * r * (τ * D))) ≡ - τ * (+ 243 * (r * r * D))
            neg r D = solve (r ∷ D ∷ τ ∷ [])
        go₃ zero refl = go₄ (parity d)
          where
          Y₁≡ : Y₁ ≡ τ * (d * d * (d * d) * (d * d * (d * d)))
          Y₁≡ = trans hY (trans (ZP.*-identityˡ Y₂) hY₂)
          go₄ : Even d ⊎ Odd d → Smaller zero t
          go₄ (inj₁ (f , hf)) = finish (split S M w oS (S⊥M M M4) (square M M4))
            where
            M = + 243 * (+ 64 * (τ * (f * f * (f * f) * (f * f * (f * f)))))
            d⁸ : (d * d * (d * d) * (d * d * (d * d))) ≡ + 256 * (f * f * (f * f) * (f * f * (f * f)))
            d⁸ = trans (cong (λ d → (d * d * (d * d) * (d * d * (d * d)))) hf) (solve (f ∷ []))
            M4 : + 243 * Y₁ ≡ M * + 4
            M4 = trans (cong (+ 243 *_) (trans Y₁≡ (cong (τ *_) d⁸))) (four (f * f * (f * f) * (f * f * (f * f))))
              where
              four : ∀ D → + 243 * (τ * (+ 256 * D)) ≡ + 243 * (+ 64 * (τ * D)) * + 4
              four D = solve (τ ∷ D ∷ [])
            value′ : E ≡ (+ 256 * (ε * X * τ)) * (f * f * (f * f) * (f * f * (f * f)))
            value′ = trans value (trans (cong ((ε * X * τ) *_) d⁸) (assoc (ε * X * τ) (f * f * (f * f) * (f * f * (f * f)))))
              where
              assoc : ∀ K D → K * (+ 256 * D) ≡ (+ 256 * K) * D
              assoc K D = solve (K ∷ D ∷ [])
            f⁸<E : ∣ (f * f * (f * f) * (f * f * (f * f))) ∣ < ∣ E ∣
            f⁸<E = smaller {E} {(f * f * (f * f) * (f * f * (f * f)))} (+ 256 * (ε * X * τ))
              (at-least-two 256 (ε * X * τ) (s≤s (s≤s z≤n)) (nonzero-factor {E} {ε * X * τ} (d * d * (d * d) * (d * d * (d * d))) E≢0 value))
              (right-nonzero {E} {+ 256 * (ε * X * τ)} {(f * f * (f * f) * (f * f * (f * f)))} E≢0 value′) value′
            finish : Split S M → Smaller zero t
            finish (P , R , P⊥R , s , p) = 3 , f ,
              pair P R (c * c) (- τ) P⊥R s (sign-neg {τ} sτ) (trans p (neg (f * f * (f * f) * (f * f * (f * f))))) (right-nonzero {E} {+ 256 * (ε * X * τ)} {(f * f * (f * f) * (f * f * (f * f)))} E≢0 value′) ,
              NP.<-≤-trans (NP.+-monoʳ-< (4 ℕ.* ∣ (f * f * (f * f) * (f * f * (f * f))) ∣) (s≤s (s≤s (s≤s (s≤s z≤n)))))
                (NP.≤-trans (NP.≤-reflexive (trans (NP.+-comm (4 ℕ.* ∣ (f * f * (f * f) * (f * f * (f * f))) ∣) 4) (sym (NP.*-suc 4 ∣ (f * f * (f * f) * (f * f * (f * f))) ∣))))
                  (NP.≤-trans (NP.*-monoʳ-≤ 4 f⁸<E) (NP.≤-reflexive (sym (NP.+-identityʳ (4 ℕ.* ∣ E ∣))))))
              where
              neg : ∀ D → - (+ 243 * (+ 64 * (τ * D))) ≡ - τ * (+ 243 * (+ 64 * D))
              neg D = solve (D ∷ τ ∷ [])
          go₄ (inj₂ od) = ⊥-elim (last sτ (odd-eighth oc) (odd-eighth od))
            where
            oc : Odd c
            oc = odd-factor {c} {c * (c * c)} (transport oS)
              where
              transport : Odd S → Odd (c * (c * (c * c)))
              transport (i , h) = i , trans (fourth c) h
            last : Sign τ → (Σ ℤ λ i → (c * c * (c * c) * (c * c * (c * c))) ≡ + 32 * i + + 1) → (Σ ℤ λ j → (d * d * (d * d) * (d * d * (d * d))) ≡ + 32 * j + + 1) → ⊥
            last (inj₁ τ1) (i , hi) (j , hj) = residue-plus (c * c * (c * c) * (c * c * (c * c))) (d * d * (d * d) * (d * d * (d * d))) w i j hi hj
              (trans (cong₂ _+_ (sym XS) (cong (+ 243 *_) (sym (trans Y₁≡ (trans (cong (_* (d * d * (d * d) * (d * d * (d * d)))) τ1) (ZP.*-identityˡ (d * d * (d * d) * (d * d * (d * d))))))))) hw)
            last (inj₂ τ1) (i , hi) (j , hj) = residue-minus (c * c * (c * c) * (c * c * (c * c))) (d * d * (d * d) * (d * d * (d * d))) w i j hi hj
              (trans (cong₂ _+_ (sym XS) (trans (minus (d * d * (d * d) * (d * d * (d * d)))) (cong (+ 243 *_) (sym (trans Y₁≡ (cong (_* (d * d * (d * d) * (d * d * (d * d)))) τ1)))))) hw)
              where
              minus : ∀ D → - (+ 243 * D) ≡ + 243 * (-[1+ 0 ] * D)
              minus D = solve (D ∷ [])

------------------------------------------------------------------------
-- X even

  -- a new pair from X = 4c⁸ and Y = −243d⁸: (2c⁴ − w), (2c⁴ + w)
  shifted : ∀ X Y₁ w c D → Coprime X (+ 243 * Y₁) → X + + 243 * Y₁ ≡ w * w →
    X ≡ + 4 * (c * c * (c * c) * (c * c * (c * c))) → Y₁ ≡ -[1+ 0 ] * D →
    Coprime (+ 2 * (c * c * (c * c)) + - w) (+ 2 * (c * c * (c * c)) + w) ×
    ((+ 2 * (c * c * (c * c)) + - w) * (+ 2 * (c * c * (c * c)) + w) ≡ + 1 * (+ 243 * (+ 1 * + 1 * D)))
  shifted X Y₁ w c D X⊥Y e hX hY = cop , product (c * c * (c * c)) hX
    where
    product : ∀ S → X ≡ + 4 * (S * S) → (+ 2 * S + - w) * (+ 2 * S + w) ≡ + 1 * (+ 243 * (+ 1 * + 1 * D))
    product S h = by3 (+ 1) (- + 1) (- + 243) e h hY (solve (X ∷ Y₁ ∷ w ∷ S ∷ D ∷ []))
    cop : Coprime (+ 2 * (c * c * (c * c)) + - w) (+ 2 * (c * c * (c * c)) + w)
    cop = coprime-sum-product {+ 2 * (c * c * (c * c)) + - w} {+ 2 * (c * c * (c * c)) + w}
      (coprime-factors {X} {+ 243 * Y₁} {(+ 2 * (c * c * (c * c)) + - w) + (+ 2 * (c * c * (c * c)) + w)} {(+ 2 * (c * c * (c * c)) + - w) * (+ 2 * (c * c * (c * c)) + w)}
        (c * c * (c * c)) (- + 1) (first (c * c * (c * c)) hX) (second (c * c * (c * c)) hX) X⊥Y)
      where
      first : ∀ S → X ≡ + 4 * (S * S) → X ≡ ((+ 2 * S + - w) + (+ 2 * S + w)) * S
      first S h = by1 (+ 1) h (solve (X ∷ S ∷ w ∷ []))
      second : ∀ S → X ≡ + 4 * (S * S) → + 243 * Y₁ ≡ ((+ 2 * S + - w) * (+ 2 * S + w)) * - + 1
      second S h = by2 (+ 1) (- + 1) e h (solve (X ∷ Y₁ ∷ S ∷ w ∷ []))

  eight : ∀ c → Even c → Σ ℤ λ m → (c * c * (c * c) * (c * c * (c * c))) ≡ + 8 * m
  eight c (f , h) = + 32 * (f * f * (f * f) * (f * f * (f * f))) , trans (cong (λ c → (c * c * (c * c) * (c * c * (c * c)))) h) (solve (f ∷ []))

  Even-eighth : ∀ c → Even (c * c * (c * c) * (c * c * (c * c))) → Even c
  Even-eighth c e = even-root (even-root (even-root e))

  -- X = 4ᵏc⁸ is divisible by 4, and by 8 unless k = 1 and c is odd
  by-four : ∀ k c X → X ≡ two k * two k * (c * c * (c * c) * (c * c * (c * c))) → Even X → Σ ℤ λ m → X ≡ + 4 * m
  by-four zero c X h (a , ha) = go (eight c (Even-eighth c (a , trans (sym (trans h (ZP.*-identityˡ (c * c * (c * c) * (c * c * (c * c)))))) ha)))
    where
    go : (Σ ℤ λ m → (c * c * (c * c) * (c * c * (c * c))) ≡ + 8 * m) → Σ ℤ λ m → X ≡ + 4 * m
    go (m , hm) = + 2 * m , trans (trans h (ZP.*-identityˡ (c * c * (c * c) * (c * c * (c * c))))) (trans hm (solve (m ∷ [])))
  by-four (suc k) c X h _ = two k * two k * (c * c * (c * c) * (c * c * (c * c))) , trans h (four (two k) (c * c * (c * c) * (c * c * (c * c))))
    where
    four : ∀ r D → (+ 2 * r) * (+ 2 * r) * D ≡ + 4 * (r * r * D)
    four r D = solve (r ∷ D ∷ [])

  by-eight : ∀ k c X → X ≡ two k * two k * (c * c * (c * c) * (c * c * (c * c))) → Even X → (Σ ℤ λ m → X ≡ + 8 * m) ⊎ (k ≡ 1)
  by-eight zero c X h (a , ha) = inj₁ (go (eight c (Even-eighth c (a , trans (sym (trans h (ZP.*-identityˡ (c * c * (c * c) * (c * c * (c * c)))))) ha))))
    where
    go : (Σ ℤ λ m → (c * c * (c * c) * (c * c * (c * c))) ≡ + 8 * m) → Σ ℤ λ m → X ≡ + 8 * m
    go (m , hm) = m , trans (trans h (ZP.*-identityˡ (c * c * (c * c) * (c * c * (c * c))))) hm
  by-eight (suc zero) c X h _ = inj₂ refl
  by-eight (suc (suc k)) c X h _ = inj₁ (+ 2 * (two k * two k * (c * c * (c * c) * (c * c * (c * c)))) , trans h (sixteen (two k) (c * c * (c * c) * (c * c * (c * c)))))
    where
    sixteen : ∀ r D → (+ 2 * (+ 2 * r)) * (+ 2 * (+ 2 * r)) * D ≡ + 8 * (+ 2 * (r * r * D))
    sixteen r D = solve (r ∷ D ∷ [])

  even-first : ∀ k t X Y₁ w ε → Coprime X (+ 243 * Y₁) → Coprime X (+ 3) → Even X → Sign ε →
    X + + 243 * Y₁ ≡ w * w → X * Y₁ ≡ ε * (two k * two k * (t * t * (t * t) * (t * t * (t * t)))) → (t * t * (t * t) * (t * t * (t * t))) ≢ + 0 → Smaller k t
  even-first k t X Y₁ w ε X⊥Y X⊥3 eX sε hw prod E≢0 =
    go (gauss Y₁ X (two k * two k) (ε * (t * t * (t * t) * (t * t * (t * t)))) Y₁⊥q (trans (ZP.*-comm Y₁ X) (trans prod (swap (two k) (t * t * (t * t) * (t * t * (t * t)))))))
    where
    swap : ∀ r E → ε * (r * r * E) ≡ r * r * (ε * E)
    swap r E = solve (ε ∷ r ∷ E ∷ [])
    X⊥Y₁ : Coprime X Y₁
    X⊥Y₁ = coprime-factors {X} {+ 243 * Y₁} {X} {Y₁} (+ 1) (+ 243) (sym (ZP.*-identityʳ X)) (ZP.*-comm (+ 243) Y₁) X⊥Y
    oY₁ : Odd Y₁
    oY₁ = pick (parity Y₁)
      where
      pick : Even Y₁ ⊎ Odd Y₁ → Odd Y₁
      pick (inj₁ e) = ⊥-elim (both-even {X} {Y₁} X⊥Y₁ eX e)
      pick (inj₂ o) = o
    Y₁⊥q : Coprime Y₁ (two k * two k)
    Y₁⊥q = coprime-times {Y₁} {two k} {two k} (odd-coprime-two {Y₁} oY₁ k) (odd-coprime-two {Y₁} oY₁ k)
    go : (Σ ℤ λ q → X ≡ two k * two k * q) → Smaller k t
    go (X₂ , hX) = go₂ (eighths X₂ Y₁ t ε X₂⊥Y₁ sε XY₂)
      where
      X₂⊥Y₁ : Coprime X₂ Y₁
      X₂⊥Y₁ = coprime-factors {X} {Y₁} {X₂} {Y₁} (two k * two k) (+ 1) (trans hX (ZP.*-comm (two k * two k) X₂)) (sym (ZP.*-identityʳ Y₁)) X⊥Y₁
      XY₂ : X₂ * Y₁ ≡ ε * (t * t * (t * t) * (t * t * (t * t)))
      XY₂ = cancelZ {two k * two k} (nonzero-product (two≢0 k) (two≢0 k)) (cancel (two k) (t * t * (t * t) * (t * t * (t * t))) hX prod)
        where
        cancel : ∀ r E → X ≡ r * r * X₂ → X * Y₁ ≡ ε * (r * r * E) → r * r * (X₂ * Y₁) ≡ r * r * (ε * E)
        cancel r E h p = by2 (- Y₁) (+ 1) h p (solve (X ∷ Y₁ ∷ X₂ ∷ r ∷ E ∷ ε ∷ []))
      go₂ : Eighth X₂ × Eighth Y₁ → Smaller k t
      go₂ ((c , _ , inj₂ refl , hX₂) , _) = ⊥-elim (not-negative X (two k * (c * c * (c * c))) w Y₁ X⊥3 (negative (two k) (c * c * (c * c)) hX hX₂) hw)
        where
        negative : ∀ r S → X ≡ r * r * X₂ → X₂ ≡ -[1+ 0 ] * (S * S) → X ≡ - (r * S * (r * S))
        negative r S h h₂ = by2 (+ 1) (r * r) h h₂ (solve (X ∷ X₂ ∷ r ∷ S ∷ []))
      go₂ ((c , _ , inj₁ refl , hX₂) , (d , τ , sτ , hY₁)) = go₃ sτ w-odd (odd-eighth od)
        where
        E = (t * t * (t * t) * (t * t * (t * t)))
        X≡ : X ≡ two k * two k * (c * c * (c * c) * (c * c * (c * c)))
        X≡ = trans hX (cong (two k * two k *_) (trans hX₂ (ZP.*-identityˡ (c * c * (c * c) * (c * c * (c * c))))))
        od : Odd d
        od = pick (parity d)
          where
          pick : Even d ⊎ Odd d → Odd d
          pick (inj₂ o) = o
          pick (inj₁ e) = ⊥-elim (even-Y (eight d e))
            where
            even-Y : (Σ ℤ λ m → (d * d * (d * d) * (d * d * (d * d))) ≡ + 8 * m) → ⊥
            even-Y (m , hm) = not-even-odd {Y₁} (+ 4 * (τ * m) , trans hY₁ (trans (cong (τ *_) hm) (solve (τ ∷ m ∷ [])))) oY₁
        w-odd : Σ ℤ λ l → w * w ≡ + 8 * l + + 1
        w-odd = pick (parity w)
          where
          pick : Even w ⊎ Odd w → Σ ℤ λ l → w * w ≡ + 8 * l + + 1
          pick (inj₂ o) = odd-square o
          pick (inj₁ (m , hm)) = ⊥-elim (clash eX oY₁)
            where
            clash : Even X → Odd Y₁ → ⊥
            clash (a , ha) (b , hb) = no-multiple (+ 2) (+ 243) (+ 2 * (m * m) + - a + - (+ 243 * b))
              (by3 (- + 1) (+ 1) (+ 243) (trans hw (even-square hm)) ha hb (solve (X ∷ Y₁ ∷ m ∷ a ∷ b ∷ [])))
        go₃ : Sign τ → (Σ ℤ λ l → w * w ≡ + 8 * l + + 1) → (Σ ℤ λ j → (d * d * (d * d) * (d * d * (d * d))) ≡ + 32 * j + + 1) → Smaller k t
        go₃ (inj₁ τ1) (l , hl) (j , hj) = ⊥-elim (clash (by-four k c X X≡ eX))
          where
          Y₁≡ : Y₁ ≡ + 32 * j + + 1
          Y₁≡ = trans hY₁ (trans (cong (_* (d * d * (d * d) * (d * d * (d * d)))) τ1) (trans (ZP.*-identityˡ (d * d * (d * d) * (d * d * (d * d)))) hj))
          clash : (Σ ℤ λ m → X ≡ + 4 * m) → ⊥
          clash (m , hm) = no-multiple (+ 4) (+ 242) (+ 2 * l + - m + - (+ 1944 * j))
            (by3 (- + 1) (+ 1) (+ 243) (trans hw hl) hm Y₁≡ (solve (X ∷ Y₁ ∷ l ∷ m ∷ j ∷ [])))
        go₃ (inj₂ τ1) (l , hl) (j , hj) = clash (by-eight k c X X≡ eX)
          where
          Y₁≡D : Y₁ ≡ -[1+ 0 ] * (d * d * (d * d) * (d * d * (d * d)))
          Y₁≡D = trans hY₁ (cong (_* (d * d * (d * d) * (d * d * (d * d)))) τ1)
          Y₁≡ : Y₁ ≡ -[1+ 0 ] * (+ 32 * j + + 1)
          Y₁≡ = trans Y₁≡D (cong (-[1+ 0 ] *_) hj)
          clash : (Σ ℤ λ m → X ≡ + 8 * m) ⊎ (k ≡ 1) → Smaller k t
          clash (inj₁ (m , hm)) = ⊥-elim (no-multiple (+ 8) (+ 244) (m + - (+ 972 * j) + - l)
            (by3 (+ 1) (- + 1) (- + 243) (trans hw hl) hm Y₁≡ (solve (X ∷ Y₁ ∷ l ∷ m ∷ j ∷ []))))
          clash (inj₂ k≡1) = finish (shifted X Y₁ w c (d * d * (d * d) * (d * d * (d * d))) X⊥Y hw (trans X≡ (cong (λ k → two k * two k * (c * c * (c * c) * (c * c * (c * c)))) k≡1)) Y₁≡D)
            where
            value : E ≡ (ε * X₂ * τ) * (d * d * (d * d) * (d * d * (d * d)))
            value = cofactor-value {X₂} {Y₁} {τ} {(d * d * (d * d) * (d * d * (d * d)))} {ε} {E} sε hY₁ XY₂
            double : ∀ S w → (+ 2 * (S * S) + - w) + (+ 2 * (S * S) + w) ≡ (+ 2 * S) * (+ 2 * S)
            double S w = solve (S ∷ w ∷ [])
            finish : Coprime (+ 2 * (c * c * (c * c)) + - w) (+ 2 * (c * c * (c * c)) + w) ×
              ((+ 2 * (c * c * (c * c)) + - w) * (+ 2 * (c * c * (c * c)) + w) ≡ + 1 * (+ 243 * (+ 1 * + 1 * (d * d * (d * d) * (d * d * (d * d)))))) → Smaller k t
            finish (cop , p) = zero , d ,
              pair (+ 2 * (c * c * (c * c)) + - w) (+ 2 * (c * c * (c * c)) + w) (+ 2 * (c * c)) (+ 1) cop (double (c * c) w) (inj₁ refl) p
                (right-nonzero {E} {ε * X₂ * τ} {(d * d * (d * d) * (d * d * (d * d)))} E≢0 value) ,
              subst (λ k → measure 0 d < measure k t) (sym k≡1)
                (NP.+-mono-≤-< (NP.*-monoʳ-≤ 4 (factor-≤ {E} {ε * X₂ * τ} {(d * d * (d * d) * (d * d * (d * d)))} E≢0 value)) (s≤s z≤n))

------------------------------------------------------------------------
-- The descent

  -- the case 3 ∣ Y
  descend : ∀ k t X Y w ε → Coprime X Y → Multiple3 Y → X + Y ≡ w * w → Sign ε →
    X * Y ≡ ε * (+ 243 * (two k * two k * (t * t * (t * t) * (t * t * (t * t))))) → (t * t * (t * t) * (t * t * (t * t))) ≢ + 0 → Smaller k t
  descend k t X Y w ε X⊥Y (y , hy) hs sε hp nz =
    go (gauss X Y (+ 243) (ε * (two k * two k * (t * t * (t * t) * (t * t * (t * t))))) (coprime-243 {X} X⊥3) (trans hp (swap (two k * two k * (t * t * (t * t) * (t * t * (t * t)))))))
    where
    swap : ∀ E → ε * (+ 243 * E) ≡ + 243 * (ε * E)
    swap E = solve (ε ∷ E ∷ [])
    X⊥3 : Coprime X (+ 3)
    X⊥3 = coprime-factors {X} {Y} {X} {+ 3} (+ 1) y (sym (ZP.*-identityʳ X)) hy X⊥Y
    go : (Σ ℤ λ q → Y ≡ + 243 * q) → Smaller k t
    go (Y₁ , hY) = split-parity (parity X)
      where
      X⊥Y₁ : Coprime X (+ 243 * Y₁)
      X⊥Y₁ = subst (Coprime X) hY X⊥Y
      hw : X + + 243 * Y₁ ≡ w * w
      hw = trans (cong (λ y → X + y) (sym hY)) hs
      product : X * Y₁ ≡ ε * (two k * two k * (t * t * (t * t) * (t * t * (t * t))))
      product = cancelZ {+ 243} (λ ()) (cancel (two k * two k * (t * t * (t * t) * (t * t * (t * t)))) hp)
        where
        cancel : ∀ E → X * Y ≡ ε * (+ 243 * E) → + 243 * (X * Y₁) ≡ + 243 * (ε * E)
        cancel E h = by2 (- X) (+ 1) hY h (solve (X ∷ Y ∷ Y₁ ∷ E ∷ ε ∷ []))
      split-parity : Even X ⊎ Odd X → Smaller k t
      split-parity (inj₁ e) = even-first k t X Y₁ w ε X⊥Y₁ X⊥3 e sε hw product nz
      split-parity (inj₂ o) = odd-first k t X Y₁ w ε X⊥Y₁ X⊥3 o sε hw product nz

  step : ∀ k t → Pair k t → Smaller k t
  step k t (pair X Y w ε X⊥Y hs sε hp nz) = go (euclid-three {X} {Y} (+ 81 * (ε * (two k * two k * (t * t * (t * t) * (t * t * (t * t)))))) (trans hp (swap (two k * two k * (t * t * (t * t) * (t * t * (t * t)))))))
    where
    swap : ∀ E → ε * (+ 243 * E) ≡ + 3 * (+ 81 * (ε * E))
    swap E = solve (ε ∷ E ∷ [])
    go : Multiple3 X ⊎ Multiple3 Y → Smaller k t
    go (inj₁ m) = descend k t Y X w ε (coprime-swap {X} {Y} X⊥Y) m (trans (ZP.+-comm Y X) hs) sε (trans (ZP.*-comm Y X) hp) nz
    go (inj₂ m) = descend k t X Y w ε X⊥Y m hs sε hp nz

no-pair : ∀ k t → Pair k t → ⊥
no-pair k t p = <-rec (λ n → ∀ k t → measure k t ≡ n → Pair k t → ⊥) descent (measure k t) k t refl p
  where
  descent : ∀ n → (∀ {m} → m < n → ∀ k t → measure k t ≡ m → Pair k t → ⊥) → ∀ k t → measure k t ≡ n → Pair k t → ⊥
  descent n ih k t refl p = go (step k t p)
    where
    go : Smaller k t → ⊥
    go (k′ , t′ , p′ , lt) = ih lt k′ t′ refl p′
