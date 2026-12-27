------------------------------------------------------------------------
-- Residues of ℤ[ω] modulo λ = 1 − ω
--
-- ω² = −1 − ω.  Put ρ(a + bω) = a + b ∈ ℤ.  Because λ = 1 − ω has norm 3
-- and ω ≡ 1 (mod λ), ρ reduces an Eisenstein integer modulo λ, with
-- values in ℤ/3:
--
--   * `ρ-⊕`, `ρ-⊗`: ρ(x + y) = ρx + ρy and
--       ρ(xy) = ρx · ρy − 3·(im x · im y), so ρ is a ring homomorphism
--       ℤ[ω] → ℤ/3 (`ρ-⊕`, `ρ-⊗`, `ρ-cong`);
--   * `ρ⇒lam`, `lam⇒ρ`: λ ∣ t  exactly when  3 ∣ ρ(t);
--   * `lam-prime`: λ ∣ s·t implies λ ∣ s or λ ∣ t (Euclid's lemma for
--       3 in ℤ, transported along ρ);
--   * `cube-re`, `cube-im`: t³ = ρ(t)³ − 3(a²b + 2ab²) + 3ab(a − b)·ω for
--       t = a + bω.  Hence t³ ≡ ρ(t)³ (mod 3) coordinatewise;
--   * `ρ-cube`: ρ(t³) ≡ ρ(t) (mod 3), since 3 ∣ r³ − r (`three-cube`);
--   * `cube-mod3`: if ρ(t) ≡ ε (mod 3) then t³ ≡ ε (mod 3).  For ε = ±1
--       this is the congruence t³ ≡ ±1 (mod 3) of the Eisenstein descent
--       for x³ + y³ = z³; `cube-lam`: λ ∣ t gives 3 ∣ t³.
--
-- "Mod 3" in ℤ[ω] means both coordinates are divisible by 3 (`Div3`).
-- All statements are proved constructively.  The coordinate identities
-- are ring identities in ℤ, proved by explicit equational reasoning from
-- the commutative ring laws of the standard library (no solver).
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 14 and Chapter 17 (the case n = 3
-- of Fermat's last theorem; check the exact section).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinResidue where

open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_; ∣_∣)
import Data.Integer.Properties as ℤP
import Data.Integer.DivMod as ℤD
import Data.Integer.Divisibility.Signed as S
import Data.Nat.Base as ℕ
import Data.Nat.Divisibility as ℕD
import Data.Nat.Primality as ℕPr
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
import Relation.Nullary.Decidable as Dec
import NumberTheory.CubeAlgebra as CA

open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; re; im; _⊗_; _⊕_; ⊖_)

------------------------------------------------------------------------
-- Small ring identities in ℤ

private
  open ≡-Reasoning

  neg1ʳ : ∀ x → x * (- + 1) ≡ - x
  neg1ʳ x = trans (ℤP.*-comm x (- + 1)) (ℤP.-1*i≡-i x)

  -- (a − k) + k = a
  sub-add : ∀ a k → (a - k) + k ≡ a
  sub-add a k = trans (ℤP.+-assoc a (- k) k)
    (trans (cong (_+_ a) (ℤP.+-inverseˡ k)) (ℤP.+-identityʳ a))

  -- (a − X) + (X + c) = a + c
  cancel-mid′ : ∀ a X c → (a + - X) + (X + c) ≡ a + c
  cancel-mid′ a X c = trans (cong (_+_ (a + - X)) (ℤP.+-comm X c)) (CA.cancel-mid a c X)

  -- (y + p) + (−p + w) = y + w
  cancel-pos : ∀ y p w → (y + p) + (- p + w) ≡ y + w
  cancel-pos y p w = begin
    (y + p) + (- p + w) ≡⟨ ℤP.+-assoc y p (- p + w) ⟩
    y + (p + (- p + w)) ≡⟨ cong (_+_ y) (sym (ℤP.+-assoc p (- p) w)) ⟩
    y + ((p + - p) + w) ≡⟨ cong (λ z → y + (z + w)) (ℤP.+-inverseʳ p) ⟩
    y + (+ 0 + w) ≡⟨ cong (_+_ y) (ℤP.+-identityˡ w) ⟩
    y + w ∎

  -- (x + z) + y = (x + y) + z
  swapʳ : ∀ x y z → (x + y) + z ≡ (x + z) + y
  swapʳ x y z = trans (ℤP.+-assoc x y z)
    (trans (cong (_+_ x) (ℤP.+-comm y z)) (sym (ℤP.+-assoc x z y)))

  -- (x + (y + z)) + w = (x + z) + (y + w)
  regroup : ∀ x y z w → (x + (y + z)) + w ≡ (x + z) + (y + w)
  regroup x y z w = begin
    (x + (y + z)) + w ≡⟨ ℤP.+-assoc x (y + z) w ⟩
    x + ((y + z) + w) ≡⟨ cong (_+_ x) (ℤP.+-assoc y z w) ⟩
    x + (y + (z + w)) ≡⟨ cong (_+_ x) (CA.+-swap y z w) ⟩
    x + (z + (y + w)) ≡⟨ sym (ℤP.+-assoc x z (y + w)) ⟩
    (x + z) + (y + w) ∎

  -- (u + v) + ((u + v) + (u + v)) = (u + (u + u)) + (v + (v + v))
  triple-add : ∀ u v → (u + v) + ((u + v) + (u + v)) ≡ (u + (u + u)) + (v + (v + v))
  triple-add u v = trans (cong (_+_ (u + v)) (CA.interchange u v u v)) (CA.interchange u v (u + u) (v + v))

  twice : ∀ a → + 2 * a ≡ a + a
  twice a = trans (ℤP.*-distribʳ-+ a (+ 1) (+ 1)) (cong₂ _+_ (ℤP.*-identityˡ a) (ℤP.*-identityˡ a))

  neg-sub : ∀ a k → - (a - k) ≡ - a + k
  neg-sub a k = trans (ℤP.neg-distrib-+ a (- k)) (cong (_+_ (- a)) (ℤP.neg-involutive k))

  expand : ∀ a b c d → (a + b) * (c + d) ≡ (a * c + b * c) + (a * d + b * d)
  expand a b c d = trans (ℤP.*-distribˡ-+ (a + b) c d)
    (cong₂ _+_ (ℤP.*-distribʳ-+ c a b) (ℤP.*-distribʳ-+ d a b))

  -- ρ(xy) in the monomials X = aa′, Y = ab′, Z = ba′, P = bb′
  ρ⊗-core : ∀ X Y Z P → (X + - P) + ((Y + Z) + - P) ≡ ((X + Z) + (Y + P)) + - (P * + 3)
  ρ⊗-core X Y Z P = begin
    (X + N) + ((Y + Z) + N) ≡⟨ CA.interchange X N (Y + Z) N ⟩
    (X + (Y + Z)) + (N + N) ≡⟨ regroup X Y Z (N + N) ⟩
    (X + Z) + (Y + (N + N)) ≡⟨ cong (_+_ (X + Z)) (sym (cancel-pos Y P (N + N))) ⟩
    (X + Z) + ((Y + P) + (N + (N + N))) ≡⟨ sym (ℤP.+-assoc (X + Z) (Y + P) (N + (N + N))) ⟩
    ((X + Z) + (Y + P)) + (N + (N + N)) ≡⟨ cong (_+_ ((X + Z) + (Y + P))) (sym neg3) ⟩
    ((X + Z) + (Y + P)) + - (P * + 3) ∎
    where
    N = - P
    neg3 : - (P * + 3) ≡ N + (N + N)
    neg3 = trans (cong -_ (sym (CA.triple P)))
      (trans (ℤP.neg-distrib-+ P (P + P)) (cong (_+_ N) (ℤP.neg-distrib-+ P P)))

------------------------------------------------------------------------
-- The residue map

ρ : Q → ℤ
ρ x = re x + im x

-- 3 divides both coordinates.
Div3 : Q → Set
Div3 x = (+ 3 S.∣ re x) × (+ 3 S.∣ im x)

-- λ = 1 − ω
lam : Q
lam = + 1 +ω (- + 1)

-- t ↦ t³, written as in the descent: x ⊗ x ⊗ x = (x ⊗ x) ⊗ x.
cube : Q → Q
cube t = t ⊗ t ⊗ t

LamDivides : Q → Set
LamDivides t = Σ Q λ q → (q ⊗ lam) E.≋ t

------------------------------------------------------------------------
-- ρ is a ring homomorphism to ℤ/3

ρ-cong : ∀ {x y} → x E.≋ y → ρ x ≡ ρ y
ρ-cong (p , q) = cong₂ _+_ p q

ρ-⊕ : ∀ x y → ρ (x ⊕ y) ≡ ρ x + ρ y
ρ-⊕ (a +ω b) (a′ +ω b′) = law a b a′ b′
  where
  law : ∀ a b a′ b′ → (a + a′) + (b + b′) ≡ (a + b) + (a′ + b′)
  law a b a′ b′ = CA.interchange a a′ b b′

ρ-⊗ : ∀ x y → ρ (x ⊗ y) ≡ ρ x * ρ y - (im x * im y) * + 3
ρ-⊗ (a +ω b) (a′ +ω b′) = law a b a′ b′
  where
  law : ∀ a b a′ b′ →
    (a * a′ - + 1 * (b * b′)) + (a * b′ + b * a′ + (- + 1) * (b * b′))
      ≡ (a + b) * (a′ + b′) - (b * b′) * + 3
  law a b a′ b′ = begin
    (a * a′ - + 1 * P) + (a * b′ + b * a′ + (- + 1) * P)
      ≡⟨ cong₂ _+_ (cong (λ w → a * a′ - w) (ℤP.*-identityˡ P))
                   (cong (λ w → a * b′ + b * a′ + w) (ℤP.-1*i≡-i P)) ⟩
    (a * a′ + - P) + ((a * b′ + b * a′) + - P)
      ≡⟨ ρ⊗-core (a * a′) (a * b′) (b * a′) P ⟩
    ((a * a′ + b * a′) + (a * b′ + P)) + - (P * + 3)
      ≡⟨ cong (_+ - (P * + 3)) (sym (expand a b a′ b′)) ⟩
    (a + b) * (a′ + b′) - P * + 3 ∎
    where
    P = b * b′

ρ-lam : ρ lam ≡ + 0
ρ-lam = refl

------------------------------------------------------------------------
-- λ ∣ t  ⇔  3 ∣ ρ t

private
  re-law : ∀ a k → (a - k) * + 1 - + 1 * (k * (- + 1)) ≡ a
  re-law a k = begin
    (a - k) * + 1 - + 1 * (k * (- + 1))
      ≡⟨ cong₂ _-_ (ℤP.*-identityʳ (a - k)) (trans (ℤP.*-identityˡ (k * (- + 1))) (neg1ʳ k)) ⟩
    (a - k) - (- k) ≡⟨ cong (_+_ (a - k)) (ℤP.neg-involutive k) ⟩
    (a - k) + k ≡⟨ sub-add a k ⟩
    a ∎

  im-law : ∀ a k → (a - k) * (- + 1) + k * + 1 + (- + 1) * (k * (- + 1)) ≡ k * + 3 - a
  im-law a k = begin
    (a - k) * (- + 1) + k * + 1 + (- + 1) * (k * (- + 1))
      ≡⟨ cong₂ _+_ (cong₂ _+_ (trans (neg1ʳ (a - k)) (neg-sub a k)) (ℤP.*-identityʳ k))
                   (trans (ℤP.-1*i≡-i (k * (- + 1))) (trans (cong -_ (neg1ʳ k)) (ℤP.neg-involutive k))) ⟩
    ((- a + k) + k) + k ≡⟨ ℤP.+-assoc (- a + k) k k ⟩
    (- a + k) + (k + k) ≡⟨ ℤP.+-assoc (- a) k (k + k) ⟩
    - a + (k + (k + k)) ≡⟨ ℤP.+-comm (- a) (k + (k + k)) ⟩
    (k + (k + k)) - a ≡⟨ cong (_- a) (CA.triple k) ⟩
    k * + 3 - a ∎

  telescope : ∀ a b → a + b - a ≡ b
  telescope a b = begin
    (a + b) - a ≡⟨ cong (_- a) (ℤP.+-comm a b) ⟩
    (b + a) - a ≡⟨ ℤP.+-assoc b a (- a) ⟩
    b + (a - a) ≡⟨ cong (_+_ b) (ℤP.+-inverseʳ a) ⟩
    b + + 0 ≡⟨ ℤP.+-identityʳ b ⟩
    b ∎

  quotient-law : ∀ d → + 0 - (d * (- + 1)) * + 3 ≡ d * + 3
  quotient-law d = begin
    + 0 - (d * (- + 1)) * + 3 ≡⟨ ℤP.+-identityˡ _ ⟩
    - ((d * (- + 1)) * + 3) ≡⟨ cong (λ w → - (w * + 3)) (neg1ʳ d) ⟩
    - ((- d) * + 3) ≡⟨ cong -_ (sym (ℤP.neg-distribˡ-* d (+ 3))) ⟩
    - - (d * + 3) ≡⟨ ℤP.neg-involutive _ ⟩
    d * + 3 ∎

ρ⇒lam : ∀ t → + 3 S.∣ ρ t → LamDivides t
ρ⇒lam (a +ω b) (S.divides k eq) =
  ((a - k) +ω k) , re-law a k ,
  trans (im-law a k) (trans (cong (_- a) (sym eq)) (telescope a b))

lam⇒ρ : ∀ t → LamDivides t → + 3 S.∣ ρ t
lam⇒ρ t (q , e) = S.divides (im q) (trans (sym (ρ-cong e)) (trans (ρ-⊗ q lam)
  (trans (cong (λ z → z - (im q * (- + 1)) * + 3) (ℤP.*-zeroʳ (ρ q))) (quotient-law (im q)))))

------------------------------------------------------------------------
-- λ is prime

private
  -- 3 ∣ x − y·3 implies 3 ∣ x.
  add-multiple : ∀ x y → + 3 S.∣ x - y * + 3 → + 3 S.∣ x
  add-multiple x y (S.divides q eq) = S.divides (q + y)
    (trans (law x y) (trans (cong (_+ y * + 3) eq) (sym (ℤP.*-distribʳ-+ (+ 3) q y))))
    where
    law : ∀ x y → x ≡ (x - y * + 3) + y * + 3
    law x y = sym (sub-add x (y * + 3))

  prime3 : ℕPr.Prime 3
  prime3 = Dec.from-yes (ℕPr.prime? 3)

-- Euclid's lemma for 3 in ℤ, from the one in ℕ.
euclid3 : ∀ x y → + 3 S.∣ x * y → + 3 S.∣ x ⊎ + 3 S.∣ y
euclid3 x y h = Sum.map (S.∣ᵤ⇒∣ {+ 3} {x}) (S.∣ᵤ⇒∣ {+ 3} {y})
  (ℕPr.euclidsLemma ∣ x ∣ ∣ y ∣ prime3 (subst (3 ℕD.∣_) (ℤP.abs-* x y) (S.∣⇒∣ᵤ h)))

lam-prime : ∀ s t → LamDivides (s ⊗ t) → LamDivides s ⊎ LamDivides t
lam-prime s t d = Sum.map (ρ⇒lam s) (ρ⇒lam t)
  (euclid3 (ρ s) (ρ t) (add-multiple (ρ s * ρ t) (im s * im t)
    (subst (+ 3 S.∣_) (ρ-⊗ s t) (lam⇒ρ (s ⊗ t) d))))

------------------------------------------------------------------------
-- Cubes

private
  -- Monomials of t = a + bω in the forms produced by `CA.cube-add`.
  module Coords (a b : ℤ) where
    A3 B3 X Y : ℤ
    A3 = CA.cube a
    B3 = CA.cube b
    X = a * (a * b)
    Y = b * (a * b)

    e-aaa : (a * a) * a ≡ A3
    e-aaa = ℤP.*-assoc a a a
    e-bbb : (b * b) * b ≡ B3
    e-bbb = ℤP.*-assoc b b b
    e-aab : (a * a) * b ≡ X
    e-aab = ℤP.*-assoc a a b
    e-abb : (a * b) * b ≡ Y
    e-abb = ℤP.*-comm (a * b) b
    e-bba : (b * b) * a ≡ Y
    e-bba = trans (ℤP.*-comm (b * b) a) (CA.m2 a b)
    e-aba : (a * b) * a ≡ X
    e-aba = trans (ℤP.*-assoc a b a) (cong (a *_) (ℤP.*-comm b a))
    e-baa : (b * a) * a ≡ X
    e-baa = trans (ℤP.*-assoc b a a) (CA.m1 a b)
    e-bab : (b * a) * b ≡ Y
    e-bab = ℤP.*-assoc b a b

    -- the cofactor of t² = (aa − bb) + (ab + ba − bb)ω, times b
    d-b : (a * b + b * a + (- + 1) * (b * b)) * b ≡ (Y + Y) + - B3
    d-b = trans (ℤP.*-distribʳ-+ b (a * b + b * a) ((- + 1) * (b * b)))
      (cong₂ _+_ (trans (ℤP.*-distribʳ-+ b (a * b) (b * a)) (cong₂ _+_ e-abb e-bab))
        (trans (cong (_* b) (ℤP.-1*i≡-i (b * b)))
          (trans (sym (ℤP.neg-distribˡ-* (b * b) b)) (cong -_ e-bbb))))

    -- (aa − bb)·a and (aa − bb)·b
    c-a : (a * a - + 1 * (b * b)) * a ≡ A3 + - Y
    c-a = trans (ℤP.*-distribʳ-+ a (a * a) (- (+ 1 * (b * b))))
      (cong₂ _+_ e-aaa (trans (sym (ℤP.neg-distribˡ-* (+ 1 * (b * b)) a))
        (cong -_ (trans (cong (_* a) (ℤP.*-identityˡ (b * b))) e-bba))))
    c-b : (a * a - + 1 * (b * b)) * b ≡ X + - B3
    c-b = trans (ℤP.*-distribʳ-+ b (a * a) (- (+ 1 * (b * b))))
      (cong₂ _+_ e-aab (trans (sym (ℤP.neg-distribˡ-* (+ 1 * (b * b)) b))
        (cong -_ (trans (cong (_* b) (ℤP.*-identityˡ (b * b))) e-bbb))))

    -- d·a
    d-a : (a * b + b * a + (- + 1) * (b * b)) * a ≡ (X + X) + - Y
    d-a = trans (ℤP.*-distribʳ-+ a (a * b + b * a) ((- + 1) * (b * b)))
      (cong₂ _+_ (trans (ℤP.*-distribʳ-+ a (a * b) (b * a)) (cong₂ _+_ e-aba e-baa))
        (trans (cong (_* a) (ℤP.-1*i≡-i (b * b)))
          (trans (sym (ℤP.neg-distribˡ-* (b * b) a)) (cong -_ e-bba))))

    -- (a + b)³ in the left-nested form
    cube-sum : (a + b) * (a + b) * (a + b) ≡ (A3 + B3) + ((X + (X + X)) + (Y + (Y + Y)))
    cube-sum = trans (ℤP.*-assoc (a + b) (a + b) (a + b)) (CA.cube-add a b)

  -- re(t³) − ρ(t)³, in the monomials
  re-core : ∀ A B X Y →
    ((A + - Y) + - ((Y + Y) + - B)) + - ((A + B) + ((X + (X + X)) + (Y + (Y + Y))))
    ≡ - ((X + (Y + Y)) + ((X + (Y + Y)) + (X + (Y + Y))))
  re-core A B X Y = begin
    ((A + - Y) + - ((Y + Y) + - B)) + - ((A + B) + V)
      ≡⟨ cong (_+ - ((A + B) + V)) L1 ⟩
    ((A + B) + - T) + - ((A + B) + V) ≡⟨ cancelS (A + B) T V ⟩
    - (T + V) ≡⟨ cong -_ (+V) ⟩
    - ((X + (Y + Y)) + ((X + (Y + Y)) + (X + (Y + Y)))) ∎
    where
    T V : ℤ
    T = Y + (Y + Y)
    V = (X + (X + X)) + T
    L1 : (A + - Y) + - ((Y + Y) + - B) ≡ (A + B) + - T
    L1 = begin
      (A + - Y) + - ((Y + Y) + - B)
        ≡⟨ cong (_+_ (A + - Y)) (trans (ℤP.neg-distrib-+ (Y + Y) (- B))
             (cong₂ _+_ (ℤP.neg-distrib-+ Y Y) (ℤP.neg-involutive B))) ⟩
      (A + - Y) + ((- Y + - Y) + B) ≡⟨ cong (_+_ (A + - Y)) (ℤP.+-comm (- Y + - Y) B) ⟩
      (A + - Y) + (B + (- Y + - Y)) ≡⟨ CA.interchange A (- Y) B (- Y + - Y) ⟩
      (A + B) + (- Y + (- Y + - Y)) ≡⟨ cong (_+_ (A + B))
        (sym (trans (ℤP.neg-distrib-+ Y (Y + Y)) (cong (_+_ (- Y)) (ℤP.neg-distrib-+ Y Y)))) ⟩
      (A + B) + - T ∎
    -- (S − T) − (S + V) = −(T + V)
    cancelS : ∀ S T V → (S + - T) + - (S + V) ≡ - (T + V)
    cancelS S T V = begin
      (S + - T) + - (S + V) ≡⟨ cong (_+_ (S + - T)) (ℤP.neg-distrib-+ S V) ⟩
      (S + - T) + (- S + - V) ≡⟨ CA.interchange S (- T) (- S) (- V) ⟩
      (S + - S) + (- T + - V) ≡⟨ cong (_+ (- T + - V)) (ℤP.+-inverseʳ S) ⟩
      + 0 + (- T + - V) ≡⟨ ℤP.+-identityˡ _ ⟩
      - T + - V ≡⟨ sym (ℤP.neg-distrib-+ T V) ⟩
      - (T + V) ∎
    +V : T + V ≡ (X + (Y + Y)) + ((X + (Y + Y)) + (X + (Y + Y)))
    +V = begin
      T + ((X + (X + X)) + T) ≡⟨ CA.+-swap T (X + (X + X)) T ⟩
      (X + (X + X)) + (T + T) ≡⟨ cong (_+_ (X + (X + X))) (sym (triple-add Y Y)) ⟩
      (X + (X + X)) + ((Y + Y) + ((Y + Y) + (Y + Y))) ≡⟨ sym (triple-add X (Y + Y)) ⟩
      (X + (Y + Y)) + ((X + (Y + Y)) + (X + (Y + Y))) ∎

  -- im(t³), in the monomials
  im-core : ∀ X Y Z → (X + - Z) + (((X + X) + - Y) + - ((Y + Y) + - Z))
    ≡ (X + - Y) + ((X + - Y) + (X + - Y))
  im-core X Y Z = begin
    (X + - Z) + (V + - ((Y + Y) + - Z))
      ≡⟨ cong (λ w → (X + - Z) + (V + w)) (trans (ℤP.neg-distrib-+ (Y + Y) (- Z))
           (cong₂ _+_ (ℤP.neg-distrib-+ Y Y) (ℤP.neg-involutive Z))) ⟩
    (X + - Z) + (V + (M + Z)) ≡⟨ cong (_+_ (X + - Z)) (sym (ℤP.+-assoc V M Z)) ⟩
    (X + - Z) + ((V + M) + Z) ≡⟨ CA.cancel-mid X (V + M) Z ⟩
    X + (V + M) ≡⟨ cong (_+_ X) (ℤP.+-assoc (X + X) (- Y) M) ⟩
    X + ((X + X) + (- Y + M)) ≡⟨ sym (ℤP.+-assoc X (X + X) (- Y + M)) ⟩
    (X + (X + X)) + (- Y + M) ≡⟨ sym (triple-add X (- Y)) ⟩
    (X + - Y) + ((X + - Y) + (X + - Y)) ∎
    where
    V M : ℤ
    V = (X + X) + - Y
    M = - Y + - Y

  cube-re-law : ∀ a b →
    (a * a - + 1 * (b * b)) * a - + 1 * ((a * b + b * a + (- + 1) * (b * b)) * b)
      - (a + b) * (a + b) * (a + b)
    ≡ (- (a * a * b + + 2 * (a * b * b))) * + 3
  cube-re-law a b = begin
    (a * a - + 1 * (b * b)) * a - + 1 * (D * b) - (a + b) * (a + b) * (a + b)
      ≡⟨ cong₂ _+_ (cong₂ _+_ c-a (cong -_ (trans (ℤP.*-identityˡ (D * b)) d-b))) (cong -_ cube-sum) ⟩
    ((A3 + - Y) + - ((Y + Y) + - B3)) + - ((A3 + B3) + ((X + (X + X)) + (Y + (Y + Y))))
      ≡⟨ re-core A3 B3 X Y ⟩
    - (U + (U + U)) ≡⟨ cong -_ (CA.triple U) ⟩
    - (U * + 3) ≡⟨ ℤP.neg-distribˡ-* U (+ 3) ⟩
    (- U) * + 3 ≡⟨ cong (λ w → (- w) * + 3) (sym (cong₂ _+_ e-aab (trans (cong (+ 2 *_) e-abb) (twice Y)))) ⟩
    (- (a * a * b + + 2 * (a * b * b))) * + 3 ∎
    where
    open Coords a b
    D = a * b + b * a + (- + 1) * (b * b)
    U = X + (Y + Y)

  cube-im-law : ∀ a b →
    (a * a - + 1 * (b * b)) * b + (a * b + b * a + (- + 1) * (b * b)) * a
      + (- + 1) * ((a * b + b * a + (- + 1) * (b * b)) * b)
    ≡ (a * b * (a - b)) * + 3
  cube-im-law a b = begin
    (a * a - + 1 * (b * b)) * b + D * a + (- + 1) * (D * b)
      ≡⟨ cong₂ _+_ (cong₂ _+_ c-b d-a) (trans (ℤP.-1*i≡-i (D * b)) (cong -_ d-b)) ⟩
    ((X + - B3) + ((X + X) + - Y)) + - ((Y + Y) + - B3)
      ≡⟨ ℤP.+-assoc (X + - B3) ((X + X) + - Y) _ ⟩
    (X + - B3) + (((X + X) + - Y) + - ((Y + Y) + - B3)) ≡⟨ im-core X Y B3 ⟩
    (X + - Y) + ((X + - Y) + (X + - Y)) ≡⟨ CA.triple (X + - Y) ⟩
    (X + - Y) * + 3
      ≡⟨ cong (_* + 3) (sym (trans (ℤP.*-distribˡ-+ (a * b) a (- b))
           (cong₂ _+_ e-aba (trans (sym (ℤP.neg-distribʳ-* (a * b) b)) (cong -_ e-abb))))) ⟩
    (a * b * (a - b)) * + 3 ∎
    where
    open Coords a b
    D = a * b + b * a + (- + 1) * (b * b)

-- t³ = ρ(t)³ − 3(a²b + 2ab²) + 3ab(a − b) ω   for t = a + bω.
cube-re : ∀ t → re (cube t) - ρ t * ρ t * ρ t ≡ (- (re t * re t * im t + + 2 * (re t * im t * im t))) * + 3
cube-re (a +ω b) = cube-re-law a b

cube-im : ∀ t → im (cube t) ≡ (re t * im t * (re t - im t)) * + 3
cube-im (a +ω b) = cube-im-law a b

private
  cube-re-div : ∀ t → + 3 S.∣ re (cube t) - ρ t * ρ t * ρ t
  cube-re-div t = S.divides (- (re t * re t * im t + + 2 * (re t * im t * im t))) (cube-re t)

  cube-im-div : ∀ t → + 3 S.∣ im (cube t)
  cube-im-div t = S.divides (re t * im t * (re t - im t)) (cube-im t)

-- 3 ∣ r³ − r.  Write r = s + 3q with s ∈ {0, 1, 2}; in each case r³ − r = 3·(…).
three-cube : ∀ r → + 3 S.∣ r * r * r - r
three-cube r = go (r ℤ.%ℕ 3) (r ℤ./ℕ 3) (ℤD.a≡a%ℕn+[a/ℕn]*n r 3) (ℤD.n%ℕd<d r 3)
  where
  -- r = m + 3q:  r³ − r = (m³ − m) + 3(3E − q), by `CA.cube-mod9`.
  cube-witness : ∀ m q k → m * (m * m) - m ≡ k * + 3 →
    (m + q * + 3) * (m + q * + 3) * (m + q * + 3) - (m + q * + 3)
    ≡ (k + (CA.E m q * + 3 - q)) * + 3
  cube-witness m q k h = begin
    w₀ * w₀ * w₀ - w₀ ≡⟨ cong (_- w₀) (ℤP.*-assoc w₀ w₀ w₀) ⟩
    CA.cube w₀ - w₀ ≡⟨ cong (_- w₀) (CA.cube-mod9 m q) ⟩
    (CA.cube m + e * + 9) - w₀ ≡⟨ cong (_+_ (CA.cube m + e * + 9)) (ℤP.neg-distrib-+ m (q * + 3)) ⟩
    (CA.cube m + e * + 9) + (- m + - (q * + 3)) ≡⟨ CA.interchange (CA.cube m) (e * + 9) (- m) (- (q * + 3)) ⟩
    (CA.cube m - m) + (e * + 9 + - (q * + 3))
      ≡⟨ cong₂ _+_ h (cong₂ _+_ (sym (CA.x3x3 e)) (ℤP.neg-distribˡ-* q (+ 3))) ⟩
    k * + 3 + ((e * + 3) * + 3 + (- q) * + 3)
      ≡⟨ sym (trans (ℤP.*-distribʳ-+ (+ 3) k (e * + 3 - q))
           (cong (_+_ (k * + 3)) (ℤP.*-distribʳ-+ (+ 3) (e * + 3) (- q)))) ⟩
    (k + (e * + 3 - q)) * + 3 ∎
    where
    w₀ = m + q * + 3
    e = CA.E m q

  go : ∀ m q → r ≡ + m + q * + 3 → m ℕ.< 3 → + 3 S.∣ r * r * r - r
  go ℕ.zero q eq _ = S.divides (+ 0 + (CA.E (+ 0) q * + 3 - q)) (trans (cong (λ z → z * z * z - z) eq) (cube-witness (+ 0) q (+ 0) refl))
  go (ℕ.suc ℕ.zero) q eq _ = S.divides (+ 0 + (CA.E (+ 1) q * + 3 - q)) (trans (cong (λ z → z * z * z - z) eq) (cube-witness (+ 1) q (+ 0) refl))
  go (ℕ.suc (ℕ.suc ℕ.zero)) q eq _ = S.divides (+ 2 + (CA.E (+ 2) q * + 3 - q)) (trans (cong (λ z → z * z * z - z) eq) (cube-witness (+ 2) q (+ 2) refl))
  go (ℕ.suc (ℕ.suc (ℕ.suc _))) _ _ (ℕ.s≤s (ℕ.s≤s (ℕ.s≤s ())))

private
  sum-law : ∀ c i r → (c - r * r * r + i) + (r * r * r - r) ≡ (c + i) - r
  sum-law c i r = begin
    ((c - R) + i) + (R - r) ≡⟨ cong (_+ (R - r)) (swapʳ c (- R) i) ⟩
    ((c + i) - R) + (R - r) ≡⟨ cong (_+_ ((c + i) - R)) (ℤP.+-comm R (- r)) ⟩
    ((c + i) - R) + (- r + R) ≡⟨ CA.cancel-mid (c + i) (- r) R ⟩
    (c + i) - r ∎
    where R = r * r * r

  split-law : ∀ c r ε → (c - r * r * r) + (r * r * r - r) + (r - ε) ≡ c + - ε
  split-law c r ε = begin
    ((c - R) + (R - r)) + (r - ε) ≡⟨ cong (_+ (r - ε)) (cancel-mid′ c R (- r)) ⟩
    (c - r) + (r - ε) ≡⟨ cancel-mid′ c r (- ε) ⟩
    c - ε ∎
    where R = r * r * r

-- ρ(t³) ≡ ρ(t) (mod 3).
ρ-cube : ∀ t → + 3 S.∣ ρ (cube t) - ρ t
ρ-cube t = subst (+ 3 S.∣_) (sum-law (re (cube t)) (im (cube t)) (ρ t))
  (S.∣m∣n⇒∣m+n
    (S.∣m∣n⇒∣m+n (cube-re-div t) (cube-im-div t))
    (three-cube (ρ t)))

-- If ρ(t) ≡ ε (mod 3) then t³ ≡ ε (mod 3).
cube-mod3 : ∀ ε t → + 3 S.∣ ρ t - ε → Div3 (cube t ⊕ ⊖ (ε +ω + 0))
cube-mod3 ε t h =
  subst (+ 3 S.∣_) (split-law (re (cube t)) (ρ t) ε)
    (S.∣m∣n⇒∣m+n (S.∣m∣n⇒∣m+n (cube-re-div t) (three-cube (ρ t))) h) ,
  subst (+ 3 S.∣_) (sym (ℤP.+-identityʳ (im (cube t)))) (cube-im-div t)

-- λ ∣ t implies 3 ∣ t³.
cube-lam : ∀ t → LamDivides t → Div3 (cube t)
cube-lam t d with cube-mod3 (+ 0) t (subst (+ 3 S.∣_) (sym (ℤP.+-identityʳ (ρ t))) (lam⇒ρ t d))
... | h₁ , h₂ = subst (+ 3 S.∣_) (ℤP.+-identityʳ (re (cube t))) h₁ ,
                 subst (+ 3 S.∣_) (ℤP.+-identityʳ (im (cube t))) h₂
