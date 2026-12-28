{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Norms from ℤ[ω] that are cubes or fourth powers (ω² = −1 − ω)
--
-- N(a + bω) = a² − ab + b² and Tr(a + bω) = 2a − b.
--
--   `coprime-conjugate`: if N(α) and Tr(α) are coprime integers, then α and
--       its conjugate are coprime.
--   `six-units`: the elements of norm 1 are ±1, ±ω, ±ω².
--   `cube-parts`: if t² + 3d² = c³ is coprime to 2t, t is odd and d is even,
--       then t = u(u² − 9v²) and d = 3v(u² − v²).
--   `fourth-root`: if N(α) = n⁴ is coprime to Tr(α), then α = ±β⁴.
--
-- Proof.  αᾱ is the given power, so α = βⁿη with η a unit
-- (`Algebra.CoprimePower.coprime-power`).  For n = 4, ω = ω⁴ is absorbed in
-- β.  For n = 3, α = (t + d) + 2dω = t + d√−3.  One of β, βω, βω² has even
-- ω-coordinate, so β = u + v√−3 may be assumed; comparing parities gives
-- η = ±1, which is a cube.
------------------------------------------------------------------------
module NumberTheory.EisensteinPowers where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime)
open import Data.Integer.Tactic.RingSolver using (solve)
open import NumberTheory.PythagoreanTriple using (Even; Odd; parity)
open import NumberTheory.CoprimeSquare using (unit-pm; sq-nat)
open import NumberTheory.IntegerResidues
open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; _≋_; _⊗_)
open import NumberTheory.EisensteinDescentSetup using (zero?E; cancelE; gcdE)
import Algebra.CoprimePower E.orderRing as CE
open import NumberTheory.EisensteinUnits using (unit-norm)

------------------------------------------------------------------------
-- Units

SixUnits : ℤ → ℤ → Set
SixUnits e f =
  ((f ≡ + 0) × ((e ≡ + 1) ⊎ (e ≡ -[1+ 0 ]))) ⊎
  ((f ≡ + 1) × ((e ≡ + 0) ⊎ (e ≡ + 1))) ⊎
  ((f ≡ -[1+ 0 ]) × ((e ≡ + 0) ⊎ (e ≡ -[1+ 0 ])))

six-units : ∀ e f → e * e + -[1+ 0 ] * (e * f) + + 1 * (f * f) ≡ + 1 → SixUnits e f
six-units e f h = go ∣ f ∣ refl total
  where
  s = ∣ + 2 * e + - f ∣
  four : (+ 2 * e + - f) * (+ 2 * e + - f) + + 3 * (f * f) ≡ + 4
  four = by1 (+ 4) h (solve (e ∷ f ∷ []))
  total : s ℕ.* s ℕ.+ 3 ℕ.* (∣ f ∣ ℕ.* ∣ f ∣) ≡ 4
  total = ZP.+-injective (trans (cong (λ w → + (s ℕ.* s) + w) (ZP.pos-* 3 (∣ f ∣ ℕ.* ∣ f ∣)))
    (trans (sym (cong₂ _+_ (sq-nat (+ 2 * e + - f)) (cong (+ 3 *_) (sq-nat f)))) four))
  one : ∀ x → x * x ≡ + 1 → (x ≡ + 1) ⊎ (x ≡ -[1+ 0 ])
  one x p = unit-pm x (record { inv = x ; inv-η = p })
  sign : ∀ f → ∣ f ∣ ≡ 1 → (f ≡ + 1) ⊎ (f ≡ -[1+ 0 ])
  sign (+ .1) refl = inj₁ refl
  sign -[1+ .0 ] refl = inj₂ refl
  root : ∀ x y → x * y ≡ + 0 → (x ≡ + 0) ⊎ (y ≡ + 0)
  root x y = ZP.i*j≡0⇒i≡0∨j≡0 x
  plus : f ≡ + 1 → SixUnits e f
  plus f1 = pick (root e (e + -[1+ 0 ]) (by2 (+ 1) (e + - f + -[1+ 0 ]) h f1 (solve (e ∷ f ∷ []))))
    where
    pick : (e ≡ + 0) ⊎ (e + -[1+ 0 ] ≡ + 0) → SixUnits e f
    pick (inj₁ p) = inj₂ (inj₁ (f1 , inj₁ p))
    pick (inj₂ p) = inj₂ (inj₁ (f1 , inj₂ (by1 (+ 1) p (solve (e ∷ [])))))
  minus : f ≡ -[1+ 0 ] → SixUnits e f
  minus f1 = pick (root e (e + + 1) (by2 (+ 1) (e + - f + + 1) h f1 (solve (e ∷ f ∷ []))))
    where
    pick : (e ≡ + 0) ⊎ (e + + 1 ≡ + 0) → SixUnits e f
    pick (inj₁ p) = inj₂ (inj₂ (f1 , inj₁ p))
    pick (inj₂ p) = inj₂ (inj₂ (f1 , inj₂ (by1 (+ 1) p (solve (e ∷ [])))))
  go : ∀ F → ∣ f ∣ ≡ F → s ℕ.* s ℕ.+ 3 ℕ.* (∣ f ∣ ℕ.* ∣ f ∣) ≡ 4 → SixUnits e f
  go 0 p _ = inj₁ (f0 , one e (by2 (+ 1) (e + - f) h f0 (solve (e ∷ f ∷ []))))
    where
    f0 : f ≡ + 0
    f0 = ZP.∣i∣≡0⇒i≡0 p
  go 1 p _ = pick (sign f p)
    where
    pick : (f ≡ + 1) ⊎ (f ≡ -[1+ 0 ]) → SixUnits e f
    pick (inj₁ q) = plus q
    pick (inj₂ q) = minus q
  go (suc (suc n)) p q = ⊥-elim (absurd 12≤4)
    where
    2≤f : 2 ℕ.≤ ∣ f ∣
    2≤f = NP.≤-trans (s≤s (s≤s z≤n)) (NP.≤-reflexive (sym p))
    12≤4 : 12 ℕ.≤ 4
    12≤4 = NP.≤-trans (NP.*-monoʳ-≤ 3 (NP.*-mono-≤ 2≤f 2≤f))
      (NP.≤-trans (NP.m≤n+m (3 ℕ.* (∣ f ∣ ℕ.* ∣ f ∣)) (s ℕ.* s)) (NP.≤-reflexive q))
    absurd : 12 ℕ.≤ 4 → ⊥
    absurd (s≤s (s≤s (s≤s (s≤s ()))))

------------------------------------------------------------------------
-- α and its conjugate

-- (pᾱ + q)α + qᾱ = pN(α) + q Tr(α) = 1
coprime-conjugate : ∀ a b → Coprime (a * a + - (a * b) + b * b) (+ 2 * a + - b) →
  CE.Coprime (a +ω b) ((a + - b) +ω (- b))
coprime-conjugate a b (p , q , e) =
  (p * (a + - b) + q) +ω (- (p * b)) , q +ω (+ 0) , re-part , im-part
  where
  re-part : ((p * (a + - b) + q) * a + - (+ 1 * ((- (p * b)) * b))) +
            (q * (a + - b) + - (+ 1 * (+ 0 * - b))) ≡ + 1
  re-part = by1 (+ 1) (bezout-eq p q (a * a + - (a * b) + b * b) (+ 2 * a + - b) e) (solve (a ∷ b ∷ p ∷ q ∷ []))
  im-part : ((p * (a + - b) + q) * b + (- (p * b)) * a + -[1+ 0 ] * ((- (p * b)) * b)) +
            (q * - b + + 0 * (a + - b) + -[1+ 0 ] * (+ 0 * - b)) ≡ + 0
  im-part = solve (a ∷ b ∷ p ∷ q ∷ [])

private
  norm-of-unit : ∀ {e f} → CE.Unit (e +ω f) → SixUnits e f
  norm-of-unit {e} {f} u = six-units e f (unit-norm (e +ω f) (CE.Unit.inv u) (CE.Unit.inv-η u))

------------------------------------------------------------------------
-- Cubes

  -- coordinates of (g + hω)³
  cr ci : ℤ → ℤ → ℤ
  cr g h = g * g * g + h * h * h + - (+ 3 * (g * (h * h)))
  ci g h = + 3 * (g * g * h) + - (+ 3 * (g * (h * h)))

  cube-coordinates : ∀ g h → CE.pow (g +ω h) 3 ≋ (cr g h +ω ci g h)
  cube-coordinates g h = re-part , im-part
    where
    re-part : let p₁ = g * + 1 + - (+ 1 * (h * + 0)) ; q₁ = g * + 0 + h * + 1 + -[1+ 0 ] * (h * + 0)
                  p₂ = g * p₁ + - (+ 1 * (h * q₁))   ; q₂ = g * q₁ + h * p₁ + -[1+ 0 ] * (h * q₁)
              in g * p₂ + - (+ 1 * (h * q₂)) ≡ g * g * g + h * h * h + - (+ 3 * (g * (h * h)))
    re-part = solve (g ∷ h ∷ [])
    im-part : let p₁ = g * + 1 + - (+ 1 * (h * + 0)) ; q₁ = g * + 0 + h * + 1 + -[1+ 0 ] * (h * + 0)
                  p₂ = g * p₁ + - (+ 1 * (h * q₁))   ; q₂ = g * q₁ + h * p₁ + -[1+ 0 ] * (h * q₁)
              in g * q₂ + h * p₂ + -[1+ 0 ] * (h * q₂) ≡ + 3 * (g * g * h) + - (+ 3 * (g * (h * h)))
    im-part = solve (g ∷ h ∷ [])

  -- (g + hω)³ = (p + q) + 2qω with p = u(u² − 9v²), q = 3v(u² − v²)
  Balanced : ℤ → ℤ → Set
  Balanced X Y = Σ ℤ λ u → Σ ℤ λ v →
    (X ≡ u * (u * u + - (+ 9 * (v * v))) + + 3 * v * (u * u + - (v * v))) ×
    (Y ≡ + 2 * (+ 3 * v * (u * u + - (v * v))))

  balanced : ∀ g h → Balanced (cr g h) (ci g h)
  balanced g h = go (parity h) (parity g)
    where
    go : Even h ⊎ Odd h → Even g ⊎ Odd g → Balanced (cr g h) (ci g h)
    go (inj₁ (k , refl)) _ = g + - k , k , re-part , im-part
      where
      re-part : g * g * g + (+ 2 * k) * (+ 2 * k) * (+ 2 * k) + - (+ 3 * (g * ((+ 2 * k) * (+ 2 * k)))) ≡
        (g + - k) * ((g + - k) * (g + - k) + - (+ 9 * (k * k))) + + 3 * k * ((g + - k) * (g + - k) + - (k * k))
      re-part = solve (g ∷ k ∷ [])
      im-part : + 3 * (g * g * (+ 2 * k)) + - (+ 3 * (g * ((+ 2 * k) * (+ 2 * k)))) ≡
        + 2 * (+ 3 * k * ((g + - k) * (g + - k) + - (k * k)))
      im-part = solve (g ∷ k ∷ [])
    -- (h − g) − gω
    go (inj₂ _) (inj₁ (k , refl)) = h + - k , - k , re-part , im-part
      where
      re-part : (+ 2 * k) * (+ 2 * k) * (+ 2 * k) + h * h * h + - (+ 3 * ((+ 2 * k) * (h * h))) ≡
        (h + - k) * ((h + - k) * (h + - k) + - (+ 9 * (- k * - k))) + + 3 * - k * ((h + - k) * (h + - k) + - (- k * - k))
      re-part = solve (h ∷ k ∷ [])
      im-part : + 3 * ((+ 2 * k) * (+ 2 * k) * h) + - (+ 3 * ((+ 2 * k) * (h * h))) ≡
        + 2 * (+ 3 * - k * ((h + - k) * (h + - k) + - (- k * - k)))
      im-part = solve (h ∷ k ∷ [])
    -- −h + (g − h)ω
    go (inj₂ (k , refl)) (inj₂ (j , refl)) = - (+ 2 * k + + 1) + - (j + - k) , j + - k , re-part , im-part
      where
      re-part :
        let g = + 2 * j + + 1 ; h = + 2 * k + + 1 ; u = - (+ 2 * k + + 1) + - (j + - k) ; v = j + - k in
        g * g * g + h * h * h + - (+ 3 * (g * (h * h))) ≡
        u * (u * u + - (+ 9 * (v * v))) + + 3 * v * (u * u + - (v * v))
      re-part = solve (j ∷ k ∷ [])
      im-part :
        let g = + 2 * j + + 1 ; h = + 2 * k + + 1 ; u = - (+ 2 * k + + 1) + - (j + - k) ; v = j + - k in
        + 3 * (g * g * h) + - (+ 3 * (g * (h * h))) ≡ + 2 * (+ 3 * v * (u * u + - (v * v)))
      im-part = solve (j ∷ k ∷ [])

CubeParts : ℤ → ℤ → Set
CubeParts t d = Σ ℤ λ u → Σ ℤ λ v →
  (t ≡ u * (u * u + - (+ 9 * (v * v)))) × (d ≡ + 3 * v * (u * u + - (v * v)))

private
  -- (p + q√−3)·η = t + d√−3 with t odd and d even forces η = ±1
  align : ∀ t d p q e f → Odd t → Even d → SixUnits e f →
    t + d ≡ (p + q) * e + - (+ 1 * (+ 2 * q * f)) →
    + 2 * d ≡ (p + q) * f + + 2 * q * e + -[1+ 0 ] * (+ 2 * q * f) →
    ((t ≡ p) × (d ≡ q)) ⊎ ((t ≡ - p) × (d ≡ - q))
  align t d p q e f (j , ht) (k , hd) six hx hy = go six
    where
    half : ∀ {x y : ℤ} → + 2 * x ≡ + 2 * y → x ≡ y
    half = cancelZ {+ 2} (λ ())
    -- f = ±1 makes p + q even, hence t + d even
    odd-f : ∀ g → f * g ≡ + 1 → ⊥
    odd-f g fg = no-multiple (+ 2) (+ 1)
        ((d * g + - (q * e * g) + q) * e + - (q * f) + - j + - k)
        (trans step t+d)
      where
      p+q : p + q ≡ + 2 * (d * g + - (q * e * g) + q)
      p+q = by2 (- g) (q + - p) hy fg (solve (d ∷ p ∷ q ∷ e ∷ f ∷ g ∷ []))
      step : + 2 * ((d * g + - (q * e * g) + q) * e + - (q * f) + - j + - k) ≡ t + d + - (+ 2 * j) + - (+ 2 * k)
      step = by2 (- e) -[1+ 0 ] p+q hx (solve (t ∷ d ∷ p ∷ q ∷ e ∷ f ∷ g ∷ j ∷ k ∷ []))
      t+d : t + d + - (+ 2 * j) + - (+ 2 * k) ≡ + 1
      t+d = by2 (+ 1) (+ 1) ht hd (solve (t ∷ d ∷ j ∷ k ∷ []))
    go : SixUnits e f → ((t ≡ p) × (d ≡ q)) ⊎ ((t ≡ - p) × (d ≡ - q))
    go (inj₁ (refl , inj₁ refl)) = inj₁ (sumd d≡q hx , d≡q)
      where
      d≡q : d ≡ q
      d≡q = half (trans hy (solve (p ∷ q ∷ [])))
      sumd : d ≡ q → t + d ≡ (p + q) * + 1 + - (+ 1 * (+ 2 * q * + 0)) → t ≡ p
      sumd h h′ = by2 (+ 1) -[1+ 0 ] h′ h (solve (t ∷ d ∷ p ∷ q ∷ []))
    go (inj₁ (refl , inj₂ refl)) = inj₂ (sumd d≡q hx , d≡q)
      where
      d≡q : d ≡ - q
      d≡q = half (trans hy (solve (p ∷ q ∷ [])))
      sumd : d ≡ - q → t + d ≡ (p + q) * -[1+ 0 ] + - (+ 1 * (+ 2 * q * + 0)) → t ≡ - p
      sumd h h′ = by2 (+ 1) -[1+ 0 ] h′ h (solve (t ∷ d ∷ p ∷ q ∷ []))
    go (inj₂ (inj₁ (h , _))) = ⊥-elim (odd-f (+ 1) (cong (_* + 1) h))
    go (inj₂ (inj₂ (h , _))) = ⊥-elim (odd-f -[1+ 0 ] (cong (_* -[1+ 0 ]) h))

cube-parts : ∀ t d c → Odd t → Even d → Coprime (t * t + + 3 * (d * d)) (+ 2 * t) →
  t * t + + 3 * (d * d) ≡ c * (c * c) → CubeParts t d
cube-parts t d c ot ed cop e =
  go (CE.coprime-power zero?E cancelE gcdE α ᾱ (c +ω + 0) 2 (coprime-conjugate (t + d) (+ 2 * d) cop′) product)
  where
  α = (t + d) +ω (+ 2 * d)
  ᾱ = ((t + d) + - (+ 2 * d)) +ω (- (+ 2 * d))
  cop′ : Coprime ((t + d) * (t + d) + - ((t + d) * (+ 2 * d)) + (+ 2 * d) * (+ 2 * d)) (+ 2 * (t + d) + - (+ 2 * d))
  cop′ = go′ cop
    where
    go′ : Coprime (t * t + + 3 * (d * d)) (+ 2 * t) →
      Coprime ((t + d) * (t + d) + - ((t + d) * (+ 2 * d)) + (+ 2 * d) * (+ 2 * d)) (+ 2 * (t + d) + - (+ 2 * d))
    go′ (p , q , h) = bezout p q ((t + d) * (t + d) + - ((t + d) * (+ 2 * d)) + (+ 2 * d) * (+ 2 * d)) (+ 2 * (t + d) + - (+ 2 * d)) same
      where
      same : p * ((t + d) * (t + d) + - ((t + d) * (+ 2 * d)) + (+ 2 * d) * (+ 2 * d)) + q * (+ 2 * (t + d) + - (+ 2 * d)) ≡ + 1
      same = by1 (+ 1) (bezout-eq p q (t * t + + 3 * (d * d)) (+ 2 * t) h) (solve (t ∷ d ∷ p ∷ q ∷ []))
  product : α ⊗ ᾱ ≋ CE.pow (c +ω + 0) 3
  product = trans re-part (sym (proj₁ (cube-coordinates c (+ 0)))) ,
            trans im-part (sym (proj₂ (cube-coordinates c (+ 0))))
    where
    re-part : (t + d) * ((t + d) + - (+ 2 * d)) + - (+ 1 * ((+ 2 * d) * - (+ 2 * d))) ≡
      c * c * c + + 0 * + 0 * + 0 + - (+ 3 * (c * (+ 0 * + 0)))
    re-part = by1 (+ 1) e (solve (t ∷ d ∷ c ∷ []))
    im-part : (t + d) * - (+ 2 * d) + (+ 2 * d) * ((t + d) + - (+ 2 * d)) + -[1+ 0 ] * ((+ 2 * d) * - (+ 2 * d)) ≡
      + 3 * (c * c * + 0) + - (+ 3 * (c * (+ 0 * + 0)))
    im-part = solve (t ∷ d ∷ c ∷ [])
  go : (Σ Q λ β → Σ Q λ η → CE.Unit η × (α ≋ CE.pow β 3 ⊗ η)) → CubeParts t d
  go (g +ω h , e′ +ω f , u , hx , hy) = finish (balanced g h)
    where
    X = cr g h
    Y = ci g h
    finish : Balanced X Y → CubeParts t d
    finish (v , w , hX , hY) = sign (align t d p q e′ f ot ed (norm-of-unit {e′} {f} u) hx′ hy′)
      where
      p = v * (v * v + - (+ 9 * (w * w)))
      q = + 3 * w * (v * v + - (w * w))
      re≡ = trans (proj₁ (cube-coordinates g h)) hX
      im≡ = trans (proj₂ (cube-coordinates g h)) hY
      hx′ : t + d ≡ (p + q) * e′ + - (+ 1 * (+ 2 * q * f))
      hx′ = trans hx (cong₂ (λ A B → A * e′ + - (+ 1 * (B * f))) re≡ im≡)
      hy′ : + 2 * d ≡ (p + q) * f + + 2 * q * e′ + -[1+ 0 ] * (+ 2 * q * f)
      hy′ = trans hy (cong₂ (λ A B → A * f + B * e′ + -[1+ 0 ] * (B * f)) re≡ im≡)
      sign : ((t ≡ p) × (d ≡ q)) ⊎ ((t ≡ - p) × (d ≡ - q)) → CubeParts t d
      sign (inj₁ (a , b)) = v , w , a , b
      sign (inj₂ (a , b)) = - v , - w , trans a neg-p , trans b neg-q
        where
        neg-p : - (v * (v * v + - (+ 9 * (w * w)))) ≡ - v * (- v * - v + - (+ 9 * (- w * - w)))
        neg-p = solve (v ∷ w ∷ [])
        neg-q : - (+ 3 * w * (v * v + - (w * w))) ≡ + 3 * - w * (- v * - v + - (- w * - w))
        neg-q = solve (v ∷ w ∷ [])

------------------------------------------------------------------------
-- Fourth powers

private
  -- (g + hω)⁴ = A + Bω
  fr fi : ℤ → ℤ → ℤ
  fr g h = (g * g + - (h * h)) * (g * g + - (h * h)) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))
  fi g h = + 2 * ((g * g + - (h * h)) * (+ 2 * (g * h) + - (h * h))) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))

  fourth-coordinates : ∀ g h → CE.pow (g +ω h) 4 ≋ (fr g h +ω fi g h)
  fourth-coordinates g h = re-part , im-part
    where
    re-part : let p₁ = g * + 1 + - (+ 1 * (h * + 0)) ; q₁ = g * + 0 + h * + 1 + -[1+ 0 ] * (h * + 0)
                  p₂ = g * p₁ + - (+ 1 * (h * q₁))   ; q₂ = g * q₁ + h * p₁ + -[1+ 0 ] * (h * q₁)
                  p₃ = g * p₂ + - (+ 1 * (h * q₂))   ; q₃ = g * q₂ + h * p₂ + -[1+ 0 ] * (h * q₂)
              in g * p₃ + - (+ 1 * (h * q₃)) ≡
        (g * g + - (h * h)) * (g * g + - (h * h)) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))
    re-part = solve (g ∷ h ∷ [])
    im-part : let p₁ = g * + 1 + - (+ 1 * (h * + 0)) ; q₁ = g * + 0 + h * + 1 + -[1+ 0 ] * (h * + 0)
                  p₂ = g * p₁ + - (+ 1 * (h * q₁))   ; q₂ = g * q₁ + h * p₁ + -[1+ 0 ] * (h * q₁)
                  p₃ = g * p₂ + - (+ 1 * (h * q₂))   ; q₃ = g * q₂ + h * p₂ + -[1+ 0 ] * (h * q₂)
              in g * q₃ + h * p₃ + -[1+ 0 ] * (h * q₃) ≡
        + 2 * ((g * g + - (h * h)) * (+ 2 * (g * h) + - (h * h))) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))
    im-part = solve (g ∷ h ∷ [])

-- The coordinates of ±(g + hω)⁴
FourthRoot : ℤ → ℤ → Set
FourthRoot a b = Σ ℤ λ g → Σ ℤ λ h →
  let A = g * g + - (h * h) ; B = + 2 * (g * h) + - (h * h) in
  ((a ≡ A * A + - (B * B)) × (b ≡ + 2 * (A * B) + - (B * B))) ⊎
  ((a ≡ - (A * A + - (B * B))) × (b ≡ - (+ 2 * (A * B) + - (B * B))))

private
  absorb : ∀ a b g h e f → SixUnits e f →
    a ≡ ((g * g + - (h * h)) * (g * g + - (h * h)) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))) * e +
        - (+ 1 * ((+ 2 * ((g * g + - (h * h)) * (+ 2 * (g * h) + - (h * h))) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))) * f)) →
    b ≡ ((g * g + - (h * h)) * (g * g + - (h * h)) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))) * f +
        (+ 2 * ((g * g + - (h * h)) * (+ 2 * (g * h) + - (h * h))) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))) * e +
        -[1+ 0 ] * ((+ 2 * ((g * g + - (h * h)) * (+ 2 * (g * h) + - (h * h))) + - ((+ 2 * (g * h) + - (h * h)) * (+ 2 * (g * h) + - (h * h)))) * f) →
    FourthRoot a b
  absorb a b g h e f six hx hy = go six
    where
    go : SixUnits e f → FourthRoot a b
    go (inj₁ (refl , inj₁ refl)) = g , h , inj₁ (trans hx (solve (g ∷ h ∷ [])) , trans hy (solve (g ∷ h ∷ [])))
    go (inj₁ (refl , inj₂ refl)) = g , h , inj₂ (trans hx (solve (g ∷ h ∷ [])) , trans hy (solve (g ∷ h ∷ [])))
    -- η = ω, 1 + ω = −ω², −ω, ω²
    go (inj₂ (inj₁ (refl , inj₁ refl))) = - h , g + - h , inj₁ (trans hx (solve (g ∷ h ∷ [])) , trans hy (solve (g ∷ h ∷ [])))
    go (inj₂ (inj₁ (refl , inj₂ refl))) = h + - g , - g , inj₂ (trans hx (solve (g ∷ h ∷ [])) , trans hy (solve (g ∷ h ∷ [])))
    go (inj₂ (inj₂ (refl , inj₁ refl))) = - h , g + - h , inj₂ (trans hx (solve (g ∷ h ∷ [])) , trans hy (solve (g ∷ h ∷ [])))
    go (inj₂ (inj₂ (refl , inj₂ refl))) = h + - g , - g , inj₁ (trans hx (solve (g ∷ h ∷ [])) , trans hy (solve (g ∷ h ∷ [])))

fourth-root : ∀ a b n → Coprime (a * a + - (a * b) + b * b) (+ 2 * a + - b) →
  a * a + - (a * b) + b * b ≡ n * n * (n * n) → FourthRoot a b
fourth-root a b n cop e =
  go (CE.coprime-power zero?E cancelE gcdE (a +ω b) ((a + - b) +ω (- b)) (n +ω + 0) 3 (coprime-conjugate a b cop) product)
  where
  product : (a +ω b) ⊗ ((a + - b) +ω (- b)) ≋ CE.pow (n +ω + 0) 4
  product = trans re-part (sym (proj₁ (fourth-coordinates n (+ 0)))) ,
            trans im-part (sym (proj₂ (fourth-coordinates n (+ 0))))
    where
    re-part : a * (a + - b) + - (+ 1 * (b * - b)) ≡
      (n * n + - (+ 0 * + 0)) * (n * n + - (+ 0 * + 0)) + - ((+ 2 * (n * + 0) + - (+ 0 * + 0)) * (+ 2 * (n * + 0) + - (+ 0 * + 0)))
    re-part = by1 (+ 1) e (solve (a ∷ b ∷ n ∷ []))
    im-part : a * - b + b * (a + - b) + -[1+ 0 ] * (b * - b) ≡
      + 2 * ((n * n + - (+ 0 * + 0)) * (+ 2 * (n * + 0) + - (+ 0 * + 0))) + - ((+ 2 * (n * + 0) + - (+ 0 * + 0)) * (+ 2 * (n * + 0) + - (+ 0 * + 0)))
    im-part = solve (a ∷ b ∷ n ∷ [])
  go : (Σ Q λ β → Σ Q λ η → CE.Unit η × ((a +ω b) ≋ CE.pow β 4 ⊗ η)) → FourthRoot a b
  go (g +ω h , e′ +ω f , u , hx , hy) = absorb a b g h e′ f (norm-of-unit {e′} {f} u)
    (trans hx (cong₂ (λ A B → A * e′ + - (+ 1 * (B * f))) (proj₁ (fourth-coordinates g h)) (proj₂ (fourth-coordinates g h))))
    (trans hy (cong₂ (λ A B → A * f + B * e′ + -[1+ 0 ] * (B * f)) (proj₁ (fourth-coordinates g h)) (proj₂ (fourth-coordinates g h))))
