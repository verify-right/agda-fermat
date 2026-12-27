------------------------------------------------------------------------
-- Identities for a primitive cube root of unity, and for ℤ[ω]
--
-- Let ω satisfy ω² = −1 − ω in a commutative ring.  Then ω³ = 1,
-- 1 + ω + ω² = 0 and
--
--   x³ + y³ = (x + y)(x + ωy)(x + ω²y),       (`cube-sum-factor`)
--   (x + y) + ω(x + ωy) + ω²(x + ω²y) = 0.    (`sum-zero`)
--
-- With λ = 1 − ω and a ring in which λ can be cancelled, if
-- x + y = λq₀, x + ωy = λq₁, x + ω²y = λq₂ then
-- q₀ − q₁ = y, q₀ − q₂ = −ω²y, q₁ − q₂ = ωy and x = λq₀ − y
-- (`Quotients`): any two of q₀, q₁, q₂ generate x and y.
-- `rearrange` turns η₀a³ + ωη₁b³ + ω²η₂c³ = 0 into
-- b³ + v c³ = w a³ for explicit units v, w.
--
-- Every identity is proved by explicit equational reasoning from the
-- commutative ring laws, in the abstract ring; `Eisenstein` specialises
-- to ℤ[ω] (`NumberTheory.EisensteinDivision`) and adds
-- N(λ) = 3, 3 = −ω²λ², cancellation of λ and the size comparison
-- N(a)³ ∣ N(z′)³ ⇒ N(a) < N(λz′) used in the descent.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to
-- Modern Number Theory", 2nd ed., Chapter 17 (Fermat's equation for
-- exponent 3; check exact section).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinCubeIdentities where

open import Algebra using (CommutativeRing)

------------------------------------------------------------------------
-- Rearrangements in a commutative ring

module Toolkit {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Algebra.Properties.Ring ring
    using (-1*x≈-x; -‿distribˡ-*; -‿distribʳ-*) public
  open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup
    using (medial) public

  dist2 : ∀ a b c d → (a + b) * (c + d) ≈ (a * c + a * d) + (b * c + b * d)
  dist2 a b c d = begin
    (a + b) * (c + d)                 ≈⟨ distribʳ (c + d) a b ⟩
    a * (c + d) + b * (c + d)         ≈⟨ +-cong (distribˡ a c d) (distribˡ b c d) ⟩
    (a * c + a * d) + (b * c + b * d) ∎

  rearr : ∀ a b c d → (a + b) + (c + d) ≈ (a + (b + c)) + d
  rearr a b c d = trans (sym (+-assoc (a + b) c d)) (+-congʳ (+-assoc a b c))

  m1 : ∀ k x y → x * (k * y) ≈ k * (x * y)
  m1 k x y = begin
    x * (k * y) ≈⟨ sym (*-assoc x k y) ⟩
    (x * k) * y ≈⟨ *-congʳ (*-comm x k) ⟩
    (k * x) * y ≈⟨ *-assoc k x y ⟩
    k * (x * y) ∎

  m2 : ∀ k x y → (k * y) * x ≈ k * (x * y)
  m2 k x y = trans (*-assoc k y x) (*-congˡ (*-comm y x))

  m3 : ∀ k l y → (k * y) * (l * y) ≈ (k * l) * (y * y)
  m3 k l y = begin
    (k * y) * (l * y) ≈⟨ *-assoc k y (l * y) ⟩
    k * (y * (l * y)) ≈⟨ *-congˡ (m1 l y y) ⟩
    k * (l * (y * y)) ≈⟨ sym (*-assoc k l (y * y)) ⟩
    (k * l) * (y * y) ∎

  sub-add : ∀ a b → (a + - b) + b ≈ a
  sub-add a b = begin
    (a + - b) + b ≈⟨ +-assoc a (- b) b ⟩
    a + (- b + b) ≈⟨ +-congˡ (-‿inverseˡ b) ⟩
    a + 0#        ≈⟨ +-identityʳ a ⟩
    a             ∎

  add-sub : ∀ x a → (x + a) + - x ≈ a
  add-sub x a = begin
    (x + a) + - x ≈⟨ +-congʳ (+-comm x a) ⟩
    (a + x) + - x ≈⟨ +-assoc a x (- x) ⟩
    a + (x + - x) ≈⟨ +-congˡ (-‿inverseʳ x) ⟩
    a + 0#        ≈⟨ +-identityʳ a ⟩
    a             ∎

  -- (x + a) − (x + b) = a − b
  diff : ∀ x a b → (x + a) + - (x + b) ≈ a + - b
  diff x a b = begin
    (x + a) + - (x + b)    ≈⟨ +-congˡ (neg-+ x b) ⟩
    (x + a) + (- x + - b)  ≈⟨ sym (+-assoc (x + a) (- x) (- b)) ⟩
    ((x + a) + - x) + - b  ≈⟨ +-congʳ (add-sub x a) ⟩
    a + - b                ∎
    where
    neg-+ : ∀ u v → - (u + v) ≈ - u + - v
    neg-+ u v = sym (⁻¹-∙-comm u v)
      where open import Algebra.Properties.AbelianGroup +-abelianGroup

  -- (a − b + c) + (b − c + d) = a + d
  cancel4 : ∀ a b c d → ((a + - b) + c) + ((b + - c) + d) ≈ a + d
  cancel4 a b c d = begin
    ((a + - b) + c) + ((b + - c) + d) ≈⟨ sym (+-assoc ((a + - b) + c) (b + - c) d) ⟩
    (((a + - b) + c) + (b + - c)) + d ≈⟨ +-congʳ (inner) ⟩
    a + d                             ∎
    where
    inner : ((a + - b) + c) + (b + - c) ≈ a
    inner = begin
      ((a + - b) + c) + (b + - c) ≈⟨ +-assoc (a + - b) c (b + - c) ⟩
      (a + - b) + (c + (b + - c)) ≈⟨ +-congˡ (trans (+-comm c (b + - c)) (sub-add b c)) ⟩
      (a + - b) + b               ≈⟨ sub-add a b ⟩
      a                           ∎

  -- (p x + q y) + (p′ x + q′ y) = (p + p′) x + (q + q′) y
  lin-add : ∀ x y p q p′ q′ →
            (p * x + q * y) + (p′ * x + q′ * y) ≈ (p + p′) * x + (q + q′) * y
  lin-add x y p q p′ q′ = trans (medial (p * x) (q * y) (p′ * x) (q′ * y))
    (+-cong (sym (distribʳ x p p′)) (sym (distribʳ y q q′)))

  -- (a − b) y = a y − b y
  sub-distribʳ : ∀ a b y → (a + - b) * y ≈ a * y + - (b * y)
  sub-distribʳ a b y = trans (distribʳ y a (- b)) (+-congˡ (sym (-‿distribˡ-* b y)))

  -- k (q − r) = k q − k r
  sub-distribˡ : ∀ k q r → k * (q + - r) ≈ k * q + - (k * r)
  sub-distribˡ k q r = trans (distribˡ k q (- r)) (+-congˡ (sym (-‿distribʳ-* k r)))

------------------------------------------------------------------------
-- A cube root of unity ω with ω² = −1 − ω

module CubeRoot {c ℓ} (R : CommutativeRing c ℓ)
                (open CommutativeRing R) (ω : Carrier) (hω : ω * ω ≈ - 1# - ω) where
  open Toolkit R
  open import Relation.Binary.Reasoning.Setoid setoid
  import Algebra.Properties.AbelianGroup +-abelianGroup as AG

  sum3 : 1# + ω + ω * ω ≈ 0#
  sum3 = begin
    (1# + ω) + ω * ω         ≈⟨ +-congˡ hω ⟩
    (1# + ω) + (- 1# + - ω)  ≈⟨ +-congˡ (AG.⁻¹-∙-comm 1# ω) ⟩
    (1# + ω) + - (1# + ω)    ≈⟨ -‿inverseʳ (1# + ω) ⟩
    0#                       ∎

  private
    s : Carrier
    s = ω + ω * ω

    one-s : 1# + s ≈ 0#
    one-s = trans (sym (+-assoc 1# ω (ω * ω))) sum3

    s-ω³ : s + ω * (ω * ω) ≈ 0#
    s-ω³ = begin
      (ω + ω * ω) + ω * (ω * ω)       ≈⟨ +-congʳ (+-congʳ (sym (*-identityʳ ω))) ⟩
      (ω * 1# + ω * ω) + ω * (ω * ω)  ≈⟨ +-congʳ (sym (distribˡ ω 1# ω)) ⟩
      ω * (1# + ω) + ω * (ω * ω)      ≈⟨ sym (distribˡ ω (1# + ω) (ω * ω)) ⟩
      ω * ((1# + ω) + ω * ω)          ≈⟨ *-congˡ sum3 ⟩
      ω * 0#                          ≈⟨ zeroʳ ω ⟩
      0#                              ∎

  -- ω + ω² = −1
  sum2 : ω + ω * ω ≈ - 1#
  sum2 = AG.inverseʳ-unique 1# s one-s

  -- ω³ = 1
  cube-one : ω * (ω * ω) ≈ 1#
  cube-one = trans (AG.inverseʳ-unique s (ω * (ω * ω)) s-ω³)
                   (sym (AG.inverseˡ-unique 1# s one-s))

  -- (ω²)² = ω
  fourth : (ω * ω) * (ω * ω) ≈ ω
  fourth = begin
    (ω * ω) * (ω * ω) ≈⟨ *-assoc ω ω (ω * ω) ⟩
    ω * (ω * (ω * ω)) ≈⟨ *-congˡ cube-one ⟩
    ω * 1#            ≈⟨ *-identityʳ ω ⟩
    ω                 ∎

  -- Q(x, y) = x² − xy + y²
  Q : Carrier → Carrier → Carrier
  Q x y = (x * x + - (x * y)) + y * y

  -- (x + ωy)(x + ω²y) = x² − xy + y²
  pair-product : ∀ x y → (x + ω * y) * (x + (ω * ω) * y) ≈ Q x y
  pair-product x y = begin
    (x + ω * y) * (x + (ω * ω) * y)
      ≈⟨ dist2 x (ω * y) x ((ω * ω) * y) ⟩
    (x * x + x * ((ω * ω) * y)) + ((ω * y) * x + (ω * y) * ((ω * ω) * y))
      ≈⟨ +-cong (+-congˡ (m1 (ω * ω) x y)) (+-cong (m2 ω x y) (m3 ω (ω * ω) y)) ⟩
    (x * x + (ω * ω) * (x * y)) + (ω * (x * y) + (ω * (ω * ω)) * (y * y))
      ≈⟨ rearr (x * x) ((ω * ω) * (x * y)) (ω * (x * y)) ((ω * (ω * ω)) * (y * y)) ⟩
    (x * x + ((ω * ω) * (x * y) + ω * (x * y))) + (ω * (ω * ω)) * (y * y)
      ≈⟨ +-cong (+-congˡ mid) (trans (*-congʳ cube-one) (*-identityˡ (y * y))) ⟩
    (x * x + - (x * y)) + y * y ∎
    where
    mid : (ω * ω) * (x * y) + ω * (x * y) ≈ - (x * y)
    mid = begin
      (ω * ω) * (x * y) + ω * (x * y) ≈⟨ sym (distribʳ (x * y) (ω * ω) ω) ⟩
      ((ω * ω) + ω) * (x * y)         ≈⟨ *-congʳ (trans (+-comm (ω * ω) ω) sum2) ⟩
      - 1# * (x * y)                  ≈⟨ -1*x≈-x (x * y) ⟩
      - (x * y)                       ∎

  -- (x + y)(x² − xy + y²) = x³ + y³
  sum-of-cubes : ∀ x y → (x + y) * Q x y ≈ x * (x * x) + y * (y * y)
  sum-of-cubes x y = begin
    (x + y) * Q x y ≈⟨ distribʳ (Q x y) x y ⟩
    x * Q x y + y * Q x y ≈⟨ +-cong (expand x) (expand y) ⟩
    ((x * (x * x) + - (x * (x * y))) + x * (y * y))
      + ((y * (x * x) + - (y * (x * y))) + y * (y * y))
      ≈⟨ +-congˡ (+-congʳ (+-congʳ yxx)) ⟩
    ((x * (x * x) + - (x * (x * y))) + x * (y * y))
      + ((x * (x * y) + - (y * (x * y))) + y * (y * y))
      ≈⟨ +-congˡ (+-congʳ (+-congˡ (-‿cong (m1 x y y)))) ⟩
    ((x * (x * x) + - (x * (x * y))) + x * (y * y))
      + ((x * (x * y) + - (x * (y * y))) + y * (y * y))
      ≈⟨ cancel4 (x * (x * x)) (x * (x * y)) (x * (y * y)) (y * (y * y)) ⟩
    x * (x * x) + y * (y * y) ∎
    where
    expand : ∀ k → k * Q x y ≈ ((k * (x * x) + - (k * (x * y))) + k * (y * y))
    expand k = begin
      k * ((x * x + - (x * y)) + y * y)
        ≈⟨ distribˡ k (x * x + - (x * y)) (y * y) ⟩
      k * (x * x + - (x * y)) + k * (y * y)
        ≈⟨ +-congʳ (sub-distribˡ k (x * x) (x * y)) ⟩
      (k * (x * x) + - (k * (x * y))) + k * (y * y) ∎
    yxx : y * (x * x) ≈ x * (x * y)
    yxx = trans (m1 x y x) (*-congˡ (*-comm y x))

  -- x³ + y³ = (x + y)(x + ωy)(x + ω²y)
  cube-sum-factor : ∀ x y → x * (x * x) + y * (y * y)
                    ≈ (x + y) * ((x + ω * y) * (x + (ω * ω) * y))
  cube-sum-factor x y = sym (trans (*-congˡ (pair-product x y)) (sum-of-cubes x y))

  -- the same product, associated to the left
  cube-sum-factor′ : ∀ x y → x * (x * x) + y * (y * y)
                     ≈ ((x + y) * (x + ω * y)) * (x + (ω * ω) * y)
  cube-sum-factor′ x y = trans (cube-sum-factor x y)
    (sym (*-assoc (x + y) (x + ω * y) (x + (ω * ω) * y)))

  -- (x + y) + ω(x + ωy) + ω²(x + ω²y) = 0
  sum-zero : ∀ x y → ((x + y) + ω * (x + ω * y)) + (ω * ω) * (x + (ω * ω) * y) ≈ 0#
  sum-zero x y = begin
    ((x + y) + ω * (x + ω * y)) + (ω * ω) * (x + (ω * ω) * y)
      ≈⟨ +-cong (+-cong t0 t1) t2 ⟩
    ((1# * x + 1# * y) + (ω * x + (ω * ω) * y)) + ((ω * ω) * x + ω * y)
      ≈⟨ +-congʳ (lin-add x y 1# 1# ω (ω * ω)) ⟩
    ((1# + ω) * x + (1# + ω * ω) * y) + ((ω * ω) * x + ω * y)
      ≈⟨ lin-add x y (1# + ω) (1# + ω * ω) (ω * ω) ω ⟩
    ((1# + ω) + ω * ω) * x + ((1# + ω * ω) + ω) * y
      ≈⟨ +-cong (*-congʳ sum3) (*-congʳ (trans coeff sum3)) ⟩
    0# * x + 0# * y
      ≈⟨ +-cong (zeroˡ x) (zeroˡ y) ⟩
    0# + 0# ≈⟨ +-identityˡ 0# ⟩
    0# ∎
    where
    t0 : x + y ≈ 1# * x + 1# * y
    t0 = sym (+-cong (*-identityˡ x) (*-identityˡ y))
    t1 : ω * (x + ω * y) ≈ ω * x + (ω * ω) * y
    t1 = trans (distribˡ ω x (ω * y)) (+-congˡ (sym (*-assoc ω ω y)))
    t2 : (ω * ω) * (x + (ω * ω) * y) ≈ (ω * ω) * x + ω * y
    t2 = begin
      (ω * ω) * (x + (ω * ω) * y)           ≈⟨ distribˡ (ω * ω) x ((ω * ω) * y) ⟩
      (ω * ω) * x + (ω * ω) * ((ω * ω) * y) ≈⟨ +-congˡ (sym (*-assoc (ω * ω) (ω * ω) y)) ⟩
      (ω * ω) * x + ((ω * ω) * (ω * ω)) * y ≈⟨ +-congˡ (*-congʳ fourth) ⟩
      (ω * ω) * x + ω * y ∎
    coeff : (1# + ω * ω) + ω ≈ (1# + ω) + ω * ω
    coeff = begin
      (1# + ω * ω) + ω ≈⟨ +-assoc 1# (ω * ω) ω ⟩
      1# + (ω * ω + ω) ≈⟨ +-congˡ (+-comm (ω * ω) ω) ⟩
      1# + (ω + ω * ω) ≈⟨ sym (+-assoc 1# ω (ω * ω)) ⟩
      (1# + ω) + ω * ω ∎

  ----------------------------------------------------------------------
  -- Replacing y by ωy permutes x + y, x + ωy, x + ω²y cyclically and
  -- keeps y³.

  shift₁ : ∀ x y → x + ω * (ω * y) ≈ x + (ω * ω) * y
  shift₁ x y = +-congˡ (sym (*-assoc ω ω y))

  shift₂ : ∀ x y → x + (ω * ω) * (ω * y) ≈ x + y
  shift₂ x y = +-congˡ (begin
    (ω * ω) * (ω * y)   ≈⟨ sym (*-assoc (ω * ω) ω y) ⟩
    ((ω * ω) * ω) * y   ≈⟨ *-congʳ (*-comm (ω * ω) ω) ⟩
    (ω * (ω * ω)) * y   ≈⟨ *-congʳ cube-one ⟩
    1# * y              ≈⟨ *-identityˡ y ⟩
    y                   ∎)

  cube-shift : ∀ y → (ω * y) * ((ω * y) * (ω * y)) ≈ y * (y * y)
  cube-shift y = begin
    (ω * y) * ((ω * y) * (ω * y))   ≈⟨ *-congˡ (m3 ω ω y) ⟩
    (ω * y) * ((ω * ω) * (y * y))   ≈⟨ *-medial ω y (ω * ω) (y * y) ⟩
    (ω * (ω * ω)) * (y * (y * y))   ≈⟨ *-congʳ cube-one ⟩
    1# * (y * (y * y))              ≈⟨ *-identityˡ _ ⟩
    y * (y * y)                     ∎
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup
            renaming (medial to *-medial) using ()

  ----------------------------------------------------------------------
  -- λ = 1 − ω and the quotients q₀, q₁, q₂

  lam : Carrier
  lam = 1# - ω

  -- cancelling λ follows from λ d = 0 ⇒ d = 0
  cancel-of-zero : (∀ d → lam * d ≈ 0# → d ≈ 0#) → ∀ {a b} → lam * a ≈ lam * b → a ≈ b
  cancel-of-zero z {a} {b} e = begin
    a                 ≈⟨ sym (sub-add a b) ⟩
    (a + - b) + b     ≈⟨ +-congʳ (z (a + - b) zero-diff) ⟩
    0# + b            ≈⟨ +-identityˡ b ⟩
    b                 ∎
    where
    zero-diff : lam * (a + - b) ≈ 0#
    zero-diff = begin
      lam * (a + - b)           ≈⟨ sub-distribˡ lam a b ⟩
      lam * a + - (lam * b)     ≈⟨ +-congʳ e ⟩
      lam * b + - (lam * b)     ≈⟨ -‿inverseʳ (lam * b) ⟩
      0#                        ∎

  module Quotients
      (cancel : ∀ {a b} → lam * a ≈ lam * b → a ≈ b)
      (x y q₀ q₁ q₂ : Carrier)
      (h₀ : x + y ≈ lam * q₀)
      (h₁ : x + ω * y ≈ lam * q₁)
      (h₂ : x + (ω * ω) * y ≈ lam * q₂)
      where

    -- λ(q − r) = A − B when A = λq and B = λr
    lam-diff : ∀ {q r A B} → A ≈ lam * q → B ≈ lam * r → lam * (q + - r) ≈ A + - B
    lam-diff hA hB = trans (sub-distribˡ lam _ _) (+-cong (sym hA) (-‿cong (sym hB)))

    -- λ y = y − ωy
    lam-y : lam * y ≈ y + - (ω * y)
    lam-y = trans (sub-distribʳ 1# ω y) (+-congʳ (*-identityˡ y))

    -- λ(−ω²) = 1 − ω²
    lam-ω² : lam * (- (ω * ω)) ≈ 1# + - (ω * ω)
    lam-ω² = begin
      lam * (- (ω * ω))                      ≈⟨ sub-distribʳ 1# ω (- (ω * ω)) ⟩
      1# * - (ω * ω) + - (ω * - (ω * ω))     ≈⟨ +-cong (*-identityˡ _) (-‿cong (sym (-‿distribʳ-* ω (ω * ω)))) ⟩
      - (ω * ω) + - (- (ω * (ω * ω)))        ≈⟨ +-congˡ (AG.⁻¹-involutive _) ⟩
      - (ω * ω) + ω * (ω * ω)                ≈⟨ +-congˡ cube-one ⟩
      - (ω * ω) + 1#                         ≈⟨ +-comm _ _ ⟩
      1# + - (ω * ω)                         ∎

    -- λ ω = ω − ω²
    lam-ω : lam * ω ≈ ω + - (ω * ω)
    lam-ω = trans (sub-distribʳ 1# ω ω) (+-congʳ (*-identityˡ ω))

    -- q₀ − q₁ = y
    q₀-q₁ : q₀ + - q₁ ≈ y
    q₀-q₁ = cancel (begin
      lam * (q₀ + - q₁)           ≈⟨ lam-diff h₀ h₁ ⟩
      (x + y) + - (x + ω * y)     ≈⟨ diff x y (ω * y) ⟩
      y + - (ω * y)               ≈⟨ sym lam-y ⟩
      lam * y                     ∎)

    -- q₀ − q₂ = −ω² y
    q₀-q₂ : q₀ + - q₂ ≈ - (ω * ω) * y
    q₀-q₂ = cancel (begin
      lam * (q₀ + - q₂)                 ≈⟨ lam-diff h₀ h₂ ⟩
      (x + y) + - (x + (ω * ω) * y)     ≈⟨ diff x y ((ω * ω) * y) ⟩
      y + - ((ω * ω) * y)               ≈⟨ +-cong (sym (*-identityˡ y)) (-‿cong refl) ⟩
      1# * y + - ((ω * ω) * y)          ≈⟨ sym (sub-distribʳ 1# (ω * ω) y) ⟩
      (1# + - (ω * ω)) * y              ≈⟨ *-congʳ (sym lam-ω²) ⟩
      (lam * - (ω * ω)) * y             ≈⟨ *-assoc lam _ y ⟩
      lam * (- (ω * ω) * y)             ∎)

    -- q₁ − q₂ = ω y
    q₁-q₂ : q₁ + - q₂ ≈ ω * y
    q₁-q₂ = cancel (begin
      lam * (q₁ + - q₂)                     ≈⟨ lam-diff h₁ h₂ ⟩
      (x + ω * y) + - (x + (ω * ω) * y)     ≈⟨ diff x (ω * y) ((ω * ω) * y) ⟩
      ω * y + - ((ω * ω) * y)               ≈⟨ sym (sub-distribʳ ω (ω * ω) y) ⟩
      (ω + - (ω * ω)) * y                   ≈⟨ *-congʳ (sym lam-ω) ⟩
      (lam * ω) * y                         ≈⟨ *-assoc lam ω y ⟩
      lam * (ω * y)                         ∎)

    -- x = λq₀ − y
    x-eq : x ≈ lam * q₀ + - y
    x-eq = begin
      x                    ≈⟨ sym (+-identityʳ x) ⟩
      x + 0#               ≈⟨ +-congˡ (sym (-‿inverseʳ y)) ⟩
      x + (y + - y)        ≈⟨ sym (+-assoc x y (- y)) ⟩
      (x + y) + - y        ≈⟨ +-congʳ h₀ ⟩
      lam * q₀ + - y       ∎

  ----------------------------------------------------------------------
  -- Step 3f: η₀a³ + ωη₁b³ + ω²η₂c³ = 0 gives b³ + v c³ = w a³
  -- with v = ω η₂ η₁⁻¹ and w = −η₀ (ωη₁)⁻¹, where i = η₁⁻¹ and
  -- (ωη₁)⁻¹ = ω² i.

  rearrange : ∀ η₀ η₁ η₂ i A B C → η₁ * i ≈ 1# →
              (η₀ * A + (ω * η₁) * B) + ((ω * ω) * η₂) * C ≈ 0# →
              B + (ω * (η₂ * i)) * C ≈ (- (η₀ * ((ω * ω) * i))) * A
  rearrange η₀ η₁ η₂ i A B C inv hyp = begin
    B + V * C                    ≈⟨ AG.inverseʳ-unique (W * A) (B + V * C) split ⟩
    - (W * A)                    ≈⟨ -‿distribˡ-* W A ⟩
    (- W) * A                    ∎
    where
    j : Carrier
    j = (ω * ω) * i
    W : Carrier
    W = η₀ * j
    V : Carrier
    V = ω * (η₂ * i)

    scale : ∀ p e → j * (p * e) ≈ (p * j) * e
    scale p e = trans (sym (*-assoc j p e)) (*-congʳ (*-comm j p))

    unit-b : (ω * η₁) * j ≈ 1#
    unit-b = begin
      (ω * η₁) * ((ω * ω) * i)   ≈⟨ *-assoc ω η₁ ((ω * ω) * i) ⟩
      ω * (η₁ * ((ω * ω) * i))   ≈⟨ *-congˡ (m1 (ω * ω) η₁ i) ⟩
      ω * ((ω * ω) * (η₁ * i))   ≈⟨ *-congˡ (trans (*-congˡ inv) (*-identityʳ (ω * ω))) ⟩
      ω * (ω * ω)                ≈⟨ cube-one ⟩
      1#                         ∎

    unit-c : ((ω * ω) * η₂) * j ≈ V
    unit-c = begin
      ((ω * ω) * η₂) * ((ω * ω) * i)  ≈⟨ medial′ (ω * ω) η₂ (ω * ω) i ⟩
      ((ω * ω) * (ω * ω)) * (η₂ * i)  ≈⟨ *-congʳ fourth ⟩
      ω * (η₂ * i)                    ∎
      where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup
              renaming (medial to medial′) using ()

    split : (W * A) + (B + V * C) ≈ 0#
    split = begin
      W * A + (B + V * C)                               ≈⟨ sym (+-assoc (W * A) B (V * C)) ⟩
      (W * A + B) + V * C                               ≈⟨ +-cong (+-congˡ (sym (trans (*-congʳ unit-b) (*-identityˡ B)))) (sym (*-congʳ unit-c)) ⟩
      (W * A + ((ω * η₁) * j) * B) + (((ω * ω) * η₂) * j) * C
        ≈⟨ +-cong (+-cong (sym (scale η₀ A)) (sym (scale (ω * η₁) B))) (sym (scale ((ω * ω) * η₂) C)) ⟩
      (j * (η₀ * A) + j * ((ω * η₁) * B)) + j * (((ω * ω) * η₂) * C)
        ≈⟨ +-cong (sym (distribˡ j _ _)) refl ⟩
      j * (η₀ * A + (ω * η₁) * B) + j * (((ω * ω) * η₂) * C)
        ≈⟨ sym (distribˡ j _ _) ⟩
      j * ((η₀ * A + (ω * η₁) * B) + ((ω * ω) * η₂) * C)  ≈⟨ *-congˡ hyp ⟩
      j * 0#                                              ≈⟨ zeroʳ j ⟩
      0# ∎

------------------------------------------------------------------------
-- The Eisenstein integers ℤ[ω], ω² = −1 − ω

module Eisenstein where
  open import Data.Integer.Base as ℤ using (ℤ; +_; _*_; _+_)
  import Data.Integer.Properties as ℤP
  import Data.Nat.Base as ℕ
  open ℕ using (ℕ)
  import Data.Nat.Properties as ℕP
  open import Data.Empty using (⊥-elim)
  open import Data.Nat.Divisibility using (_∣_; ∣-refl; ∣⇒≤)
  open import Data.Product.Base using (_,_; proj₁; proj₂)
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

  open import Function.Base using (id)
  open import Relation.Binary.PropositionalEquality
    using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
  open ≡-Reasoning using ()

  open import NumberTheory.EisensteinDivision using (module E)
  open E using (_+ω_; re; im; norm; _⊗_; _⊕_; ⊖_; zeroQ; oneQ; _≋_; orderRing; norm-*)
  open import NumberTheory.EisensteinGCD using (size; norm-size)

  ω : E.Q
  ω = + 0 +ω + 1

  ω²=-1-ω : ω ⊗ ω ≋ (⊖ oneQ) ⊕ (⊖ ω)
  ω²=-1-ω = refl , refl

  open CubeRoot orderRing ω ω²=-1-ω public

  -- N(λ) = 3 and 3 = −ω²λ²
  norm-lam : norm lam ≡ + 3
  norm-lam = refl

  three-eq : (+ 3 +ω + 0) ≋ (⊖ (ω ⊗ ω)) ⊗ (lam ⊗ lam)
  three-eq = refl , refl

  -- λ is a non-zero-divisor: λ d = 0 gives 3 d = conj(λ) λ d = 0.
  private
    module RR = CommutativeRing orderRing

    three-times : ∀ d₁ d₂ → (+ 3 +ω + 0) ⊗ (d₁ +ω d₂) ≋ ((+ 3 * d₁) +ω (+ 3 * d₂))
    three-times d₁ d₂ =
      trans (cong (λ t → + 3 * d₁ + t) (refl {x = ℤ.- (+ 1 * (+ 0 * d₂))}))
            (ℤP.+-identityʳ (+ 3 * d₁)) ,
      trans (cong₂ ℤ._+_ (trans (cong (λ t → + 3 * d₂ + t) (ℤP.*-zeroˡ d₁))
                                (ℤP.+-identityʳ (+ 3 * d₂)))
                         (cong ((ℤ.- + 1) *_) (ℤP.*-zeroˡ d₂)))
            (ℤP.+-identityʳ (+ 3 * d₂))

    conj-lam : (+ 3 +ω + 0) ≋ E.conj lam ⊗ lam
    conj-lam = refl , refl

    three-zero : ∀ d → lam ⊗ d ≋ zeroQ → (+ 3 +ω + 0) ⊗ d ≋ zeroQ
    three-zero d e = begin
      (+ 3 +ω + 0) ⊗ d      ≈⟨ RR.*-cong conj-lam (RR.refl {d}) ⟩
      (E.conj lam ⊗ lam) ⊗ d ≈⟨ RR.*-assoc (E.conj lam) lam d ⟩
      E.conj lam ⊗ (lam ⊗ d) ≈⟨ RR.*-cong (RR.refl {E.conj lam}) e ⟩
      E.conj lam ⊗ zeroQ     ≈⟨ RR.zeroʳ (E.conj lam) ⟩
      zeroQ                  ∎
      where open import Relation.Binary.Reasoning.Setoid RR.setoid

    lam-zero : ∀ d → lam ⊗ d ≋ zeroQ → d ≋ zeroQ
    lam-zero (d₁ +ω d₂) e =
      cancel d₁ (proj₁ (RR.trans (RR.sym (three-times d₁ d₂)) (three-zero (d₁ +ω d₂) e))) ,
      cancel d₂ (proj₂ (RR.trans (RR.sym (three-times d₁ d₂)) (three-zero (d₁ +ω d₂) e)))
      where
      cancel : ∀ d → + 3 * d ≡ + 0 → d ≡ + 0
      cancel d h = ℤP.*-cancelˡ-≡ (+ 3) d (+ 0) (trans h (sym (ℤP.*-zeroʳ (+ 3))))

  cancel-lam : ∀ {a b} → lam ⊗ a ≋ lam ⊗ b → a ≋ b
  cancel-lam = cancel-of-zero lam-zero

  ----------------------------------------------------------------------
  -- Sizes: N(xy) = N(x)N(y), N(λ) = 3 and the comparison of step 3h

  size-cong : ∀ {x y} → x ≋ y → size x ≡ size y
  size-cong {_ +ω _} {_ +ω _} (refl , refl) = refl

  size-mul : ∀ x y → size (x ⊗ y) ≡ size x ℕ.* size y
  size-mul x y = ℤP.+-injective (begin
    + size (x ⊗ y)          ≡⟨ sym (norm-size (x ⊗ y)) ⟩
    norm (x ⊗ y)            ≡⟨ norm-* x y ⟩
    norm x * norm y         ≡⟨ cong₂ _*_ (norm-size x) (norm-size y) ⟩
    + size x * + size y     ≡⟨ sym (ℤP.pos-* (size x) (size y)) ⟩
    + (size x ℕ.* size y)   ∎)
    where open ≡-Reasoning

  size-lam : size lam ≡ 3
  size-lam = refl

  -- N(λz) = 3 N(z)
  size-lam-mul : ∀ z → size (lam ⊗ z) ≡ 3 ℕ.* size z
  size-lam-mul z = trans (size-mul lam z) (cong (ℕ._* size z) size-lam)

  -- N(a³) = N(a)³
  size-cube : ∀ a → size (a ⊗ (a ⊗ a)) ≡ size a ℕ.* (size a ℕ.* size a)
  size-cube a = trans (size-mul a (a ⊗ a)) (cong (size a ℕ.*_) (size-mul a a))

  -- a unit has size 1
  unit-size : ∀ u v → u ⊗ v ≋ oneQ → size u ≡ 1
  unit-size u v e = ℕP.m*n≡1⇒m≡1 (size u) (size v)
    (trans (sym (size-mul u v)) (size-cong e))

  -- multiplying by a unit keeps the size
  unit-mul-size : ∀ u v x → u ⊗ v ≋ oneQ → size (u ⊗ x) ≡ size x
  unit-mul-size u v x e = trans (size-mul u x)
    (trans (cong (ℕ._* size x) (unit-size u v e)) (ℕP.+-identityʳ (size x)))

  -- s³ ≤ t³ gives s ≤ t
  cube-reflect : ∀ s t → s ℕ.* (s ℕ.* s) ℕ.≤ t ℕ.* (t ℕ.* t) → s ℕ.≤ t
  cube-reflect s t le = go (ℕP.≤-<-connex s t)
    where
    go : s ℕ.≤ t ⊎ t ℕ.< s → s ℕ.≤ t
    go (inj₁ s≤t) = s≤t
    go (inj₂ t<s) = ⊥-elim (ℕP.<⇒≱ (ℕP.*-mono-< t<s (ℕP.*-mono-< t<s t<s)) le)

  -- Step 3h: N(a)³ ∣ N(z′)³ and z′ ≠ 0 give N(a) < N(λ z′)
  descent-size : ∀ a z′ → 0 ℕ.< size z′ →
                 size a ℕ.* (size a ℕ.* size a) ∣ size z′ ℕ.* (size z′ ℕ.* size z′) →
                 size a ℕ.< size (lam ⊗ z′)
  descent-size a z′ pos dvd = subst (size a ℕ.<_) (sym (size-lam-mul z′))
    (ℕP.≤-<-trans (cube-reflect (size a) (size z′) (∣⇒≤ {{ℕ.>-nonZero (pos-cube pos)}} dvd))
                  (lt3 pos))
    where
    pos-cube : ∀ {t} → 0 ℕ.< t → 0 ℕ.< t ℕ.* (t ℕ.* t)
    pos-cube {t} p = ℕP.*-mono-< p (ℕP.*-mono-< p p)
    lt3 : ∀ {t} → 0 ℕ.< t → t ℕ.< 3 ℕ.* t
    lt3 {t} p = ℕP.m<m+n t (ℕP.+-mono-< p (subst (0 ℕ.<_) (sym (ℕP.+-identityʳ t)) p))
