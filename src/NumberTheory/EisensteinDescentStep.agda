------------------------------------------------------------------------
-- One step of the descent for x³ + y³ = u z³ in ℤ[ω] (case λ ∣ z)
--
-- A solution of  x³ + y³ = u z³  with x, y coprime, u a unit, z ≠ 0 and
-- λ ∣ z yields another solution (b, V c, W, a) with N(a) < N(z).
--
-- With λ = 1 − ω write x + y = λ q₀, x + ωy = λ q₁, x + ω²y = λ q₂.
-- Then q₀ − q₁ = y, q₀ − q₂ = −ω² y, q₁ − q₂ = ωy and
-- λ³ q₀ q₁ q₂ = x³ + y³ = u λ³ z′³.  The q_i are pairwise coprime
-- (`cop₀₁`, `cop₀₂`, `cop₁₂`: x and y lie in the ideal (q_i, q_j)),
-- so each q_i is a cube times a unit (`cube-factors3`).  Exactly one
-- q_i is divisible by λ; after replacing y by ωy or ω²y it is q₀.
-- The relation q₀ + ωq₁ + ω²q₂ = 0 becomes b³ + V c³ = W a³ with
-- V, W units.  Reducing modulo 3 (`unit-mod3`) gives V = ±1, so
-- (b, Vc) is a solution with right-hand side W a³ and λ ∣ a.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 17 (check exact section).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinDescentStep where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_)
import Data.Integer.Properties as ℤP
import Data.Integer.Divisibility.Signed as S
import Data.Nat.Base as ℕ
import Data.Nat.Divisibility as ℕD
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as PE
open import Relation.Nullary using (¬_)

import NumberTheory.CubeAlgebra as CA
open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; re; im; _⊗_; _⊕_; ⊖_; zeroQ; oneQ; _≋_; orderRing)
open import NumberTheory.EisensteinGCD using (size; size-zero)
open import NumberTheory.EisensteinCubeIdentities using (module Toolkit; module Eisenstein)
open import NumberTheory.EisensteinResidue
open import NumberTheory.EisensteinUnits using (unit-one; unit-minus-one)
open import NumberTheory.EisensteinDescentSetup
open import NumberTheory.EisensteinDescentMod3

open Eisenstein using (ω)
import Algebra.CoprimePower orderRing as CP
import Algebra.Properties.AbelianGroup RR.+-abelianGroup as AG
private
  module IntLaws where
    open PE.≡-Reasoning

    neg-sub : ∀ x y → - (x + - y) ≡ - x + y
    neg-sub x y = trans (ℤP.neg-distrib-+ x (- y)) (cong (λ w → (- x) + w) (ℤP.neg-involutive y))

    sum-mod3-law : ∀ A B a b → a + b ≡ (A + B) - ((A - a) + (B - b))
    sum-mod3-law A B a b = sym (begin
      (A + B) + - ((A + - a) + (B + - b))
        ≡⟨ cong (λ w → (A + B) + w) (ℤP.neg-distrib-+ (A + - a) (B + - b)) ⟩
      (A + B) + (- (A + - a) + - (B + - b))
        ≡⟨ cong (λ w → (A + B) + w) (cong₂ _+_ (neg-sub A a) (neg-sub B b)) ⟩
      (A + B) + ((- A + a) + (- B + b))
        ≡⟨ cong (λ w → (A + B) + w) (CA.interchange (- A) a (- B) b) ⟩
      (A + B) + ((- A + - B) + (a + b))
        ≡⟨ sym (ℤP.+-assoc (A + B) (- A + - B) (a + b)) ⟩
      ((A + B) + (- A + - B)) + (a + b)
        ≡⟨ cong (λ w → ((A + B) + w) + (a + b)) (sym (ℤP.neg-distrib-+ A B)) ⟩
      ((A + B) + - (A + B)) + (a + b)
        ≡⟨ cong (λ w → w + (a + b)) (ℤP.+-inverseʳ (A + B)) ⟩
      + 0 + (a + b)
        ≡⟨ ℤP.+-identityˡ (a + b) ⟩
      a + b ∎)

    -- (-w) * 3 = -(w * 3)
    neg-times3 : ∀ w → (- w) * + 3 ≡ - (w * + 3)
    neg-times3 w = sym (ℤP.neg-distribˡ-* w (+ 3))

    omega-law : ∀ a c n → a + (+ 1 * c - (+ 1 * n) * + 3) ≡ (a + c) + (- n) * + 3
    omega-law a c n = begin
      a + (+ 1 * c + - ((+ 1 * n) * + 3))
        ≡⟨ cong (λ w → a + w) (cong₂ _+_ (ℤP.*-identityˡ c) (cong (λ w → - (w * + 3)) (ℤP.*-identityˡ n))) ⟩
      a + (c + - (n * + 3))
        ≡⟨ sym (ℤP.+-assoc a c _) ⟩
      (a + c) + - (n * + 3)
        ≡⟨ cong (λ w → (a + c) + w) (sym (neg-times3 n)) ⟩
      (a + c) + (- n) * + 3 ∎

    two-c : ∀ c → + 2 * c ≡ c + c
    two-c c = trans (ℤP.*-distribʳ-+ c (+ 1) (+ 1)) (cong₂ _+_ (ℤP.*-identityˡ c) (ℤP.*-identityˡ c))

    omega²-law : ∀ a c n → a + (- + 2 * c - (- + 1 * n) * + 3) ≡ (a + c) + (n - c) * + 3
    omega²-law a c n = begin
      a + ((- + 2) * c + - (((- + 1) * n) * + 3))
        ≡⟨ cong (λ w → a + w) (cong₂ _+_ (trans (sym (ℤP.neg-distribˡ-* (+ 2) c)) (cong -_ (two-c c)))
             (cong (λ w → - (w * + 3)) (ℤP.-1*i≡-i n))) ⟩
      a + (- (c + c) + - ((- n) * + 3))
        ≡⟨ cong (λ w → a + w) (cong (λ w → - (c + c) + - w) (neg-times3 n)) ⟩
      a + (- (c + c) + - - (n * + 3))
        ≡⟨ cong (λ w → a + (- (c + c) + w)) (ℤP.neg-involutive (n * + 3)) ⟩
      a + (- (c + c) + n3)
        ≡⟨ cong (λ w → a + w) (sym step) ⟩
      a + (c + (n3 + - (c * + 3)))
        ≡⟨ sym (ℤP.+-assoc a c _) ⟩
      (a + c) + (n3 + - (c * + 3))
        ≡⟨ cong (λ w → (a + c) + w) (sym (trans (ℤP.*-distribʳ-+ (+ 3) n (- c)) (cong (λ w → n3 + w) (neg-times3 c)))) ⟩
      (a + c) + (n - c) * + 3 ∎
      where
      n3 = n * + 3
      step : c + (n3 + - (c * + 3)) ≡ - (c + c) + n3
      step = begin
        c + (n3 + - (c * + 3))  ≡⟨ cong (λ w → c + (n3 + - w)) (sym (CA.triple c)) ⟩
        c + (n3 + - (c + (c + c))) ≡⟨ cong (λ w → c + (n3 + w)) (ℤP.neg-distrib-+ c (c + c)) ⟩
        c + (n3 + (- c + - (c + c))) ≡⟨ cong (λ w → c + w) (CA.+-swap n3 (- c) (- (c + c))) ⟩
        c + (- c + (n3 + - (c + c))) ≡⟨ sym (ℤP.+-assoc c (- c) _) ⟩
        (c + - c) + (n3 + - (c + c)) ≡⟨ cong (λ w → w + (n3 + - (c + c))) (ℤP.+-inverseʳ c) ⟩
        + 0 + (n3 + - (c + c)) ≡⟨ ℤP.+-identityˡ _ ⟩
        n3 + - (c + c) ≡⟨ ℤP.+-comm n3 _ ⟩
        - (c + c) + n3 ∎

  open IntLaws using (sum-mod3-law; omega-law; omega²-law)

open import Relation.Binary.Reasoning.Setoid RR.setoid

------------------------------------------------------------------------
-- The ideal (p, r) and pairwise coprimality of q₀, q₁, q₂

Ideal : Q → Q → Q → Set
Ideal p r t = Σ Q λ α → Σ Q λ β → α ⊗ p ⊕ β ⊗ r ≋ t

id-p : ∀ {p r} → Ideal p r p
id-p {p} {r} = oneQ , zeroQ , (begin
  oneQ ⊗ p ⊕ zeroQ ⊗ r  ≈⟨ +c (RR.*-identityˡ p) (RR.zeroˡ r) ⟩
  p ⊕ zeroQ             ≈⟨ RR.+-identityʳ p ⟩
  p                     ∎)

id-r : ∀ {p r} → Ideal p r r
id-r {p} {r} = zeroQ , oneQ , (begin
  zeroQ ⊗ p ⊕ oneQ ⊗ r  ≈⟨ +c (RR.zeroˡ p) (RR.*-identityˡ r) ⟩
  zeroQ ⊕ r             ≈⟨ RR.+-identityˡ r ⟩
  r                     ∎)

id-resp : ∀ {p r t t′} → Ideal p r t → t ≋ t′ → Ideal p r t′
id-resp (α , β , e) h = α , β , RR.trans e h

id-⊕ : ∀ {p r t t′} → Ideal p r t → Ideal p r t′ → Ideal p r (t ⊕ t′)
id-⊕ {p} {r} {t} {t′} (α , β , e) (α′ , β′ , e′) = (α ⊕ α′) , (β ⊕ β′) , (begin
  (α ⊕ α′) ⊗ p ⊕ (β ⊕ β′) ⊗ r            ≈⟨ RR.sym (T.lin-add p r α β α′ β′) ⟩
  (α ⊗ p ⊕ β ⊗ r) ⊕ (α′ ⊗ p ⊕ β′ ⊗ r)    ≈⟨ +c e e′ ⟩
  t ⊕ t′                                 ∎)

id-⊗ : ∀ {p r t} k → Ideal p r t → Ideal p r (k ⊗ t)
id-⊗ {p} {r} {t} k (α , β , e) = (k ⊗ α) , (k ⊗ β) , (begin
  (k ⊗ α) ⊗ p ⊕ (k ⊗ β) ⊗ r  ≈⟨ +c (RR.*-assoc k α p) (RR.*-assoc k β r) ⟩
  k ⊗ (α ⊗ p) ⊕ k ⊗ (β ⊗ r)  ≈⟨ RR.sym (RR.distribˡ k (α ⊗ p) (β ⊗ r)) ⟩
  k ⊗ (α ⊗ p ⊕ β ⊗ r)        ≈⟨ *c (rf k) e ⟩
  k ⊗ t                      ∎)

id-⊖ : ∀ {p r t} → Ideal p r t → Ideal p r (⊖ t)
id-⊖ h = id-resp (id-⊗ (⊖ oneQ) h) (T.-1*x≈-x _)

-- If x, y ∈ (p, r) and x, y are coprime, then p, r are coprime.
cop-ideal : ∀ {p r x y} → Ideal p r x → Ideal p r y → CP.Coprime x y → CP.Coprime p r
cop-ideal hx hy (s , t , e) = id-resp (id-⊕ (id-⊗ s hx) (id-⊗ t hy)) e

private
  ω-aux₁ : ∀ y → ⊖ ω ⊗ (⊖ (ω ⊗ ω) ⊗ y) ≋ y
  ω-aux₁ y = begin
    ⊖ ω ⊗ (⊖ (ω ⊗ ω) ⊗ y)   ≈⟨ RR.sym (RR.*-assoc (⊖ ω) (⊖ (ω ⊗ ω)) y) ⟩
    (⊖ ω ⊗ ⊖ (ω ⊗ ω)) ⊗ y   ≈⟨ *c (neg-mul ω (ω ⊗ ω)) (rf y) ⟩
    (ω ⊗ (ω ⊗ ω)) ⊗ y       ≈⟨ *c Eisenstein.cube-one (rf y) ⟩
    oneQ ⊗ y                ≈⟨ RR.*-identityˡ y ⟩
    y                       ∎

  ω-aux₂ : ∀ y → (ω ⊗ ω) ⊗ (ω ⊗ y) ≋ y
  ω-aux₂ y = begin
    (ω ⊗ ω) ⊗ (ω ⊗ y)   ≈⟨ RR.sym (RR.*-assoc (ω ⊗ ω) ω y) ⟩
    ((ω ⊗ ω) ⊗ ω) ⊗ y   ≈⟨ *c (RR.trans (RR.*-assoc ω ω ω) Eisenstein.cube-one) (rf y) ⟩
    oneQ ⊗ y            ≈⟨ RR.*-identityˡ y ⟩
    y                   ∎

  q₀-from : ∀ {q₀ q₁ y} → q₀ ⊕ ⊖ q₁ ≋ y → q₀ ≋ y ⊕ q₁
  q₀-from {q₀} {q₁} {y} e = RR.trans (RR.sym (T.sub-add q₀ q₁)) (+cr q₁ e)

-- x = λq₀ − y, q₀ − q₁ = y, q₀ − q₂ = −ω²y, q₁ − q₂ = ωy and
-- gcd(x, y) = 1 give pairwise coprime q₀, q₁, q₂.
module Pairwise {x y q₀ q₁ q₂ : Q} (cop : CP.Coprime x y)
    (xe : x ≋ lam ⊗ q₀ ⊕ ⊖ y) (e₀₁ : q₀ ⊕ ⊖ q₁ ≋ y)
    (e₀₂ : q₀ ⊕ ⊖ q₂ ≋ ⊖ (ω ⊗ ω) ⊗ y) (e₁₂ : q₁ ⊕ ⊖ q₂ ≋ ω ⊗ y) where

  -- x ∈ (q₀, r) once y ∈ (q₀, r)
  x-in : ∀ {r} → Ideal q₀ r y → Ideal q₀ r x
  x-in yI = id-resp (id-⊕ (id-⊗ lam id-p) (id-⊖ yI)) (RR.sym xe)

  y₀₁ : Ideal q₀ q₁ y
  y₀₁ = id-resp (id-⊕ id-p (id-⊖ id-r)) e₀₁

  cop₀₁ : CP.Coprime q₀ q₁
  cop₀₁ = cop-ideal (x-in y₀₁) y₀₁ cop

  y₀₂ : Ideal q₀ q₂ y
  y₀₂ = id-resp (id-⊗ (⊖ ω) (id-resp (id-⊕ id-p (id-⊖ id-r)) e₀₂)) (ω-aux₁ y)

  cop₀₂ : CP.Coprime q₀ q₂
  cop₀₂ = cop-ideal (x-in y₀₂) y₀₂ cop

  y₁₂ : Ideal q₁ q₂ y
  y₁₂ = id-resp (id-⊗ (ω ⊗ ω) (id-resp (id-⊕ id-p (id-⊖ id-r)) e₁₂)) (ω-aux₂ y)

  q₀₁₂ : Ideal q₁ q₂ q₀
  q₀₁₂ = id-resp (id-⊕ y₁₂ id-p) (RR.sym (q₀-from e₀₁))

  cop₁₂ : CP.Coprime q₁ q₂
  cop₁₂ = cop-ideal (id-resp (id-⊕ (id-⊗ lam q₀₁₂) (id-⊖ y₁₂)) (RR.sym xe)) y₁₂ cop

------------------------------------------------------------------------
-- Pairwise coprime p, q, r with p q r = w³ are cubes times units

cube-unit : Q → Q → Set
cube-unit p d = Σ Q λ η → CP.Unit η × (p ≋ cb d ⊗ η)

cube-of : Q → Set
cube-of p = Σ Q λ d → cube-unit p d

cube-from : ∀ {p q w} → CP.Coprime p q → p ⊗ q ≋ cb w → cube-of p
cube-from {p} {q} {w} cop e with copow p q w cop (RR.trans e (RR.sym (pow3 w)))
... | d , η , u , h = d , η , u , RR.trans h (*c (pow3 d) (rf η))

cube-factors3 : ∀ {p q r w} → CP.Coprime p q → CP.Coprime p r → CP.Coprime q r →
                p ⊗ (q ⊗ r) ≋ cb w → cube-of p × cube-of q × cube-of r
cube-factors3 {p} {q} {r} {w} cpq cpr cqr e =
  cube-from {p} {q ⊗ r} {w} (CP.coprime-* cpq cpr) e ,
  cube-from {q} {p ⊗ r} {w} (CP.coprime-* (CP.coprime-sym cpq) cqr) eq ,
  cube-from {r} {p ⊗ q} {w} (CP.coprime-* (CP.coprime-sym cpr) (CP.coprime-sym cqr)) er
  where
  eq : q ⊗ (p ⊗ r) ≋ cb w
  eq = RR.trans (RR.sym (T.m1 q p r)) e
  er : r ⊗ (p ⊗ q) ≋ cb w
  er = RR.trans (RR.sym (T.m1 r p q)) (RR.trans (*c (rf p) (RR.*-comm r q)) e)

------------------------------------------------------------------------
-- λ divides x + y, x + ωy and x + ω²y

private

  3∣-resp : ∀ {m n} → m ≡ n → + 3 S.∣ m → + 3 S.∣ n
  3∣-resp e h = subst (+ 3 S.∣_) e h

  -- 3 ∣ ρ(cb t) − ρ t
  ρ-cb : ∀ t → + 3 S.∣ ρ (cb t) - ρ t
  ρ-cb t = 3∣-resp (cong (λ w → w - ρ t) (ρ-cong (cube≋cb t))) (ρ-cube t)

-- x³ + y³ = u z³ with λ ∣ z gives λ ∣ x + y.
lam-sum : ∀ {x y u z} → cb x ⊕ cb y ≋ u ⊗ cb z → LamDivides z → LamDivides (x ⊕ y)
lam-sum {x} {y} {u} {z} eq lz = ρ⇒lam (x ⊕ y) (3∣-resp (sym (ρ-⊕ x y)) h₃)
  where
  l₁ : LamDivides (cb x ⊕ cb y)
  l₁ = lam-resp (lam-mulˡ (lam-cb lz) u) (RR.sym eq)
  h₁ : + 3 S.∣ ρ (cb x) + ρ (cb y)
  h₁ = 3∣-resp (ρ-⊕ (cb x) (cb y)) (lam⇒ρ (cb x ⊕ cb y) l₁)
  h₃ : + 3 S.∣ ρ x + ρ y
  h₃ = 3∣-resp (sym (sum-mod3-law (ρ (cb x)) (ρ (cb y)) (ρ x) (ρ y)))
         (S.∣m∣n⇒∣m-n h₁ (S.∣m∣n⇒∣m+n (ρ-cb x) (ρ-cb y)))

lam-ωy : ∀ {x y} → LamDivides (x ⊕ y) → LamDivides (x ⊕ ω ⊗ y)
lam-ωy {x} {y} l = ρ⇒lam (x ⊕ ω ⊗ y) (3∣-resp (sym (trans (ρ-⊕ x (ω ⊗ y))
    (trans (cong (λ w → ρ x + w) (ρ-⊗ ω y)) (omega-law (ρ x) (ρ y) (im y)))))
  (add-3k′ (- im y) (3∣-resp (ρ-⊕ x y) (lam⇒ρ (x ⊕ y) l))))
  where add-3k′ : ∀ {m} k → + 3 S.∣ m → + 3 S.∣ m + k * + 3
        add-3k′ k h = S.∣m∣n⇒∣m+n h (S.divides k refl)

lam-ω²y : ∀ {x y} → LamDivides (x ⊕ y) → LamDivides (x ⊕ (ω ⊗ ω) ⊗ y)
lam-ω²y {x} {y} l = ρ⇒lam (x ⊕ (ω ⊗ ω) ⊗ y) (3∣-resp (sym (trans (ρ-⊕ x ((ω ⊗ ω) ⊗ y))
    (trans (cong (λ w → ρ x + w) (ρ-⊗ (ω ⊗ ω) y)) (omega²-law (ρ x) (ρ y) (im y)))))
  (S.∣m∣n⇒∣m+n (3∣-resp (ρ-⊕ x y) (lam⇒ρ (x ⊕ y) l)) (S.divides (im y - ρ y) refl)))

-- a multiple of λ is λ times a quotient
quot : ∀ {t} → LamDivides t → Σ Q λ q → t ≋ lam ⊗ q
quot (q , e) = q , RR.trans (RR.sym e) (RR.*-comm q lam)

------------------------------------------------------------------------
-- q₀ q₁ q₂ = u z′³ with pairwise coprime q_i: each q_i is a cube times a unit

record Cubes (q₀ q₁ q₂ z′ : Q) : Set where
  field
    a b c η₀ η₁ η₂ R : Q
    u₀ : CP.Unit η₀
    u₁ : CP.Unit η₁
    u₂ : CP.Unit η₂
    e₀ : q₀ ≋ cb a ⊗ η₀
    e₁ : q₁ ≋ cb b ⊗ η₁
    e₂ : q₂ ≋ cb c ⊗ η₂
    cz : cb z′ ≋ cb a ⊗ R

cubes : ∀ {q₀ q₁ q₂ u z′} → CP.Unit u → CP.Coprime q₀ q₁ → CP.Coprime q₀ q₂ →
        CP.Coprime q₁ q₂ → q₀ ⊗ (q₁ ⊗ q₂) ≋ u ⊗ cb z′ → Cubes q₀ q₁ q₂ z′
cubes {q₀} {q₁} {q₂} {u} {z′} uu c₀₁ c₀₂ c₁₂ e = record
  { a = a ; b = b ; c = c ; η₀ = u ⊗ η₀′ ; η₁ = η₁ ; η₂ = η₂ ; R = η₀′ ⊗ (q₁ ⊗ q₂)
  ; u₀ = unit-mul uu u₀′ ; u₁ = u₁ ; u₂ = u₂
  ; e₀ = begin
      q₀                    ≈⟨ RR.sym (RR.*-identityˡ q₀) ⟩
      oneQ ⊗ q₀             ≈⟨ *c (RR.sym (CP.Unit.inv-η uu)) (rf q₀) ⟩
      (u ⊗ v) ⊗ q₀          ≈⟨ RR.*-assoc u v q₀ ⟩
      u ⊗ p                 ≈⟨ *c (rf u) e₀′ ⟩
      u ⊗ (cb a ⊗ η₀′)      ≈⟨ T.m1 (cb a) u η₀′ ⟩
      cb a ⊗ (u ⊗ η₀′)      ∎
  ; e₁ = e₁ ; e₂ = e₂
  ; cz = begin
      cb z′                       ≈⟨ RR.sym pe ⟩
      p ⊗ (q₁ ⊗ q₂)              ≈⟨ *c e₀′ (rf (q₁ ⊗ q₂)) ⟩
      (cb a ⊗ η₀′) ⊗ (q₁ ⊗ q₂)   ≈⟨ RR.*-assoc (cb a) η₀′ (q₁ ⊗ q₂) ⟩
      cb a ⊗ (η₀′ ⊗ (q₁ ⊗ q₂))   ∎ }
  where
  v : Q
  v = CP.Unit.inv uu
  p : Q
  p = v ⊗ q₀
  cp₁ : CP.Coprime p q₁
  cp₁ = CP.coprime-sym (cop-unit-right (CP.coprime-sym c₀₁) uu′)
    where uu′ = unit-sym uu
  cp₂ : CP.Coprime p q₂
  cp₂ = CP.coprime-sym (cop-unit-right (CP.coprime-sym c₀₂) (unit-sym uu))
  pe : p ⊗ (q₁ ⊗ q₂) ≋ cb z′
  pe = begin
    (v ⊗ q₀) ⊗ (q₁ ⊗ q₂)   ≈⟨ RR.*-assoc v q₀ (q₁ ⊗ q₂) ⟩
    v ⊗ (q₀ ⊗ (q₁ ⊗ q₂))   ≈⟨ *c (rf v) e ⟩
    v ⊗ (u ⊗ cb z′)        ≈⟨ RR.sym (RR.*-assoc v u (cb z′)) ⟩
    (v ⊗ u) ⊗ cb z′        ≈⟨ *c (RR.trans (RR.*-comm v u) (CP.Unit.inv-η uu)) (rf (cb z′)) ⟩
    oneQ ⊗ cb z′           ≈⟨ RR.*-identityˡ (cb z′) ⟩
    cb z′                  ∎
  F : cube-of p × cube-of q₁ × cube-of q₂
  F = cube-factors3 {p} {q₁} {q₂} {z′} cp₁ cp₂ c₁₂ pe
  a b c η₀′ η₁ η₂ : Q
  a = proj₁ (proj₁ F)
  η₀′ = proj₁ (proj₂ (proj₁ F))
  u₀′ : CP.Unit η₀′
  u₀′ = proj₁ (proj₂ (proj₂ (proj₁ F)))
  e₀′ : p ≋ cb a ⊗ η₀′
  e₀′ = proj₂ (proj₂ (proj₂ (proj₁ F)))
  b = proj₁ (proj₁ (proj₂ F))
  η₁ = proj₁ (proj₂ (proj₁ (proj₂ F)))
  u₁ : CP.Unit η₁
  u₁ = proj₁ (proj₂ (proj₂ (proj₁ (proj₂ F))))
  e₁ : q₁ ≋ cb b ⊗ η₁
  e₁ = proj₂ (proj₂ (proj₂ (proj₁ (proj₂ F))))
  c = proj₁ (proj₂ (proj₂ F))
  η₂ = proj₁ (proj₂ (proj₂ (proj₂ F)))
  u₂ : CP.Unit η₂
  u₂ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ F))))
  e₂ : q₂ ≋ cb c ⊗ η₂
  e₂ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ F))))

------------------------------------------------------------------------
-- The product and the linear relation of the quotients

open import Algebra.Properties.CommutativeSemigroup RR.*-commutativeSemigroup
  using () renaming (medial to *-medial)

-- λ³ ≠ 0
cb-lam≢0 : ¬ cb lam ≋ zeroQ
cb-lam≢0 h with trans (sym (Eisenstein.size-cube lam)) (Eisenstein.size-cong h)
... | ()

triple : ∀ a b c → (lam ⊗ a) ⊗ (lam ⊗ b) ⊗ (lam ⊗ c) ≋ cb lam ⊗ (a ⊗ (b ⊗ c))
triple a b c = begin
  ((lam ⊗ a) ⊗ (lam ⊗ b)) ⊗ (lam ⊗ c)
    ≈⟨ *c (*-medial lam a lam b) (rf (lam ⊗ c)) ⟩
  ((lam ⊗ lam) ⊗ (a ⊗ b)) ⊗ (lam ⊗ c)
    ≈⟨ *-medial (lam ⊗ lam) (a ⊗ b) lam c ⟩
  ((lam ⊗ lam) ⊗ lam) ⊗ ((a ⊗ b) ⊗ c)
    ≈⟨ *c (RR.*-assoc lam lam lam) (RR.*-assoc a b c) ⟩
  cb lam ⊗ (a ⊗ (b ⊗ c)) ∎

-- x³ + y³ = u z³, z = z′ λ and x + ω^i y = λ q_i give q₀ q₁ q₂ = u z′³.
product-eq : ∀ {x y u z z′ q₀ q₁ q₂} → cb x ⊕ cb y ≋ u ⊗ cb z → z′ ⊗ lam ≋ z →
             x ⊕ y ≋ lam ⊗ q₀ → x ⊕ ω ⊗ y ≋ lam ⊗ q₁ → x ⊕ (ω ⊗ ω) ⊗ y ≋ lam ⊗ q₂ →
             q₀ ⊗ (q₁ ⊗ q₂) ≋ u ⊗ cb z′
product-eq {x} {y} {u} {z} {z′} {q₀} {q₁} {q₂} eq ez h₀ h₁ h₂ =
  cancelE {cb lam} cb-lam≢0 (begin
    cb lam ⊗ (q₀ ⊗ (q₁ ⊗ q₂))                  ≈⟨ RR.sym (triple q₀ q₁ q₂) ⟩
    ((lam ⊗ q₀) ⊗ (lam ⊗ q₁)) ⊗ (lam ⊗ q₂)     ≈⟨ *c (*c (RR.sym h₀) (RR.sym h₁)) (RR.sym h₂) ⟩
    ((x ⊕ y) ⊗ (x ⊕ ω ⊗ y)) ⊗ (x ⊕ (ω ⊗ ω) ⊗ y) ≈⟨ RR.sym (Eisenstein.cube-sum-factor′ x y) ⟩
    cb x ⊕ cb y                                ≈⟨ eq ⟩
    u ⊗ cb z                                   ≈⟨ *c (rf u) (cb-cong (RR.sym ez)) ⟩
    u ⊗ cb (z′ ⊗ lam)                          ≈⟨ *c (rf u) (cb-mul z′ lam) ⟩
    u ⊗ (cb z′ ⊗ cb lam)                       ≈⟨ *c (rf u) (RR.*-comm (cb z′) (cb lam)) ⟩
    u ⊗ (cb lam ⊗ cb z′)                       ≈⟨ T.m1 (cb lam) u (cb z′) ⟩
    cb lam ⊗ (u ⊗ cb z′)                       ∎)

-- q₀ + ωq₁ + ω²q₂ = 0
relation : ∀ {x y q₀ q₁ q₂} → x ⊕ y ≋ lam ⊗ q₀ → x ⊕ ω ⊗ y ≋ lam ⊗ q₁ →
           x ⊕ (ω ⊗ ω) ⊗ y ≋ lam ⊗ q₂ → (q₀ ⊕ ω ⊗ q₁) ⊕ (ω ⊗ ω) ⊗ q₂ ≋ zeroQ
relation {x} {y} {q₀} {q₁} {q₂} h₀ h₁ h₂ = Eisenstein.cancel-lam (begin
  lam ⊗ ((q₀ ⊕ ω ⊗ q₁) ⊕ (ω ⊗ ω) ⊗ q₂)
    ≈⟨ RR.distribˡ lam (q₀ ⊕ ω ⊗ q₁) ((ω ⊗ ω) ⊗ q₂) ⟩
  lam ⊗ (q₀ ⊕ ω ⊗ q₁) ⊕ lam ⊗ ((ω ⊗ ω) ⊗ q₂)
    ≈⟨ +c (RR.distribˡ lam q₀ (ω ⊗ q₁)) (T.m1 (ω ⊗ ω) lam q₂) ⟩
  (lam ⊗ q₀ ⊕ lam ⊗ (ω ⊗ q₁)) ⊕ (ω ⊗ ω) ⊗ (lam ⊗ q₂)
    ≈⟨ +cr ((ω ⊗ ω) ⊗ (lam ⊗ q₂)) (+cl (lam ⊗ q₀) (T.m1 ω lam q₁)) ⟩
  (lam ⊗ q₀ ⊕ ω ⊗ (lam ⊗ q₁)) ⊕ (ω ⊗ ω) ⊗ (lam ⊗ q₂)
    ≈⟨ +c (+c (RR.sym h₀) (*c (rf ω) (RR.sym h₁))) (*c (rf (ω ⊗ ω)) (RR.sym h₂)) ⟩
  ((x ⊕ y) ⊕ ω ⊗ (x ⊕ ω ⊗ y)) ⊕ (ω ⊗ ω) ⊗ (x ⊕ (ω ⊗ ω) ⊗ y)
    ≈⟨ Eisenstein.sum-zero x y ⟩
  zeroQ
    ≈⟨ RR.sym (RR.zeroʳ lam) ⟩
  lam ⊗ zeroQ ∎)

------------------------------------------------------------------------
-- b³ + V c³ = W a³ with 3 ∣ a³, b³ ≡ ±1, c³ ≡ ±1 (mod 3): V = ±1

V-pm : ∀ {A B C V W} → CP.Unit V → Div3 A →
       (Div3 (B ⊕ ⊖ one′) ⊎ Div3 (B ⊕ ⊖ minus-one′)) →
       (Div3 (C ⊕ ⊖ one′) ⊎ Div3 (C ⊕ ⊖ minus-one′)) →
       B ⊕ V ⊗ C ≋ W ⊗ A → V ≋ one′ ⊎ V ≋ minus-one′
V-pm {A} {B} {C} {V} {W} uV dA rb rc e = go rb rc
  where
  w : Q
  w = CP.Unit.inv uV
  inv : V ⊗ w ≋ oneQ
  inv = CP.Unit.inv-η uV
  res : ∀ {eb ec t} → Div3 (B ⊕ ⊖ eb) → Div3 (C ⊕ ⊖ ec) → ec ⊗ ec ≋ oneQ →
        eb ⊗ ec ≋ ⊖ t → Div3 (V ⊕ ⊖ t)
  res {eb} {ec} {t} db dc sq h =
    Div3-resp {V ⊕ eb ⊗ ec} {V ⊕ ⊖ t} (+cl V h) (unit-mod3 {A} {B} {C} {V} {W} {eb} {ec} dA db dc e sq)
  go : (Div3 (B ⊕ ⊖ one′) ⊎ Div3 (B ⊕ ⊖ minus-one′)) →
       (Div3 (C ⊕ ⊖ one′) ⊎ Div3 (C ⊕ ⊖ minus-one′)) → V ≋ one′ ⊎ V ≋ minus-one′
  go (inj₁ db) (inj₁ dc) = inj₂ (unit-minus-one V w inv (res {one′} {one′} {minus-one′} db dc (refl , refl) (refl , refl)))
  go (inj₁ db) (inj₂ dc) = inj₁ (unit-one V w inv (res {one′} {minus-one′} {one′} db dc (refl , refl) (refl , refl)))
  go (inj₂ db) (inj₁ dc) = inj₁ (unit-one V w inv (res {minus-one′} {one′} {one′} db dc (refl , refl) (refl , refl)))
  go (inj₂ db) (inj₂ dc) = inj₂ (unit-minus-one V w inv (res {minus-one′} {minus-one′} {minus-one′} db dc (refl , refl) (refl , refl)))

-- V = ±1 gives V² = 1 and V³ = V
V-sq : ∀ {V} → V ≋ one′ ⊎ V ≋ minus-one′ → V ⊗ V ≋ oneQ
V-sq {V} (inj₁ h) = RR.trans (*c {V} {one′} {V} {one′} h h) (refl , refl)
V-sq {V} (inj₂ h) = RR.trans (*c {V} {minus-one′} {V} {minus-one′} h h) (refl , refl)

------------------------------------------------------------------------
-- The descent step when λ ∣ q₀

record NewSol (z : Q) : Set where
  field
    a b c W : Q
    cop     : CP.Coprime b c
    uW      : CP.Unit W
    a≢0     : ¬ a ≋ zeroQ
    la      : LamDivides a
    eq      : cb b ⊕ cb c ≋ W ⊗ cb a
    sm      : size a ℕ.< size z

lam-unit-cancel : ∀ {t η} → CP.Unit η → LamDivides (t ⊗ η) → LamDivides t
lam-unit-cancel {t} {η} uη l = lam-resp (lam-mulʳ l (CP.Unit.inv uη)) (begin
  (t ⊗ η) ⊗ CP.Unit.inv uη   ≈⟨ RR.*-assoc t η (CP.Unit.inv uη) ⟩
  t ⊗ (η ⊗ CP.Unit.inv uη)   ≈⟨ *c (rf t) (CP.Unit.inv-η uη) ⟩
  t ⊗ oneQ                   ≈⟨ RR.*-identityʳ t ⟩
  t                          ∎)

-- a cube is nonzero when its root is
cb≢0 : ∀ {t} → ¬ t ≋ zeroQ → ¬ cb t ≋ zeroQ
cb≢0 {t} t≢0 h = t≢0 (size-zero t (go (ℕP.m*n≡0⇒m≡0∨n≡0 (size t) s0)))
  where
  s0 : size t ℕ.* (size t ℕ.* size t) ≡ 0
  s0 = trans (sym (Eisenstein.size-cube t)) (Eisenstein.size-cong h)
  go : size t ≡ 0 ⊎ size t ℕ.* size t ≡ 0 → size t ≡ 0
  go (inj₁ p) = p
  go (inj₂ p) with ℕP.m*n≡0⇒m≡0∨n≡0 (size t) p
  ... | inj₁ q = q
  ... | inj₂ q = q

-- (kη)·B = k·q when q = Bη
twist : ∀ k η B q → q ≋ B ⊗ η → (k ⊗ η) ⊗ B ≋ k ⊗ q
twist k η B q e = begin
  (k ⊗ η) ⊗ B   ≈⟨ RR.*-assoc k η B ⟩
  k ⊗ (η ⊗ B)   ≈⟨ *c (rf k) (RR.*-comm η B) ⟩
  k ⊗ (B ⊗ η)   ≈⟨ *c (rf k) (RR.sym e) ⟩
  k ⊗ q         ∎

-- b³η coprime to r gives b coprime to r
cop-cb : ∀ {b η r} → CP.Coprime (cb b ⊗ η) r → CP.Coprime b r
cop-cb {b} {η} {r} k = cop-divisor {b} {(b ⊗ b) ⊗ η} {r}
  (cop-resp k (RR.*-assoc b (b ⊗ b) η) (rf r))

-- coprime cubes (up to units) have coprime roots
cop-roots : ∀ {b c η₁ η₂} → CP.Coprime (cb b ⊗ η₁) (cb c ⊗ η₂) → CP.Coprime b c
cop-roots {b} {c} k = CP.coprime-sym (cop-cb (CP.coprime-sym (cop-cb k)))

-- The cube data is a parameter, so that its (expensive) construction is never unfolded.
core′ : ∀ {x y u z z′ q₀ q₁ q₂} → CP.Coprime x y → ¬ z ≋ zeroQ → z′ ⊗ lam ≋ z →
        cb x ⊕ cb y ≋ u ⊗ cb z → x ⊕ y ≋ lam ⊗ q₀ → x ⊕ ω ⊗ y ≋ lam ⊗ q₁ →
        x ⊕ (ω ⊗ ω) ⊗ y ≋ lam ⊗ q₂ → LamDivides q₀ → CP.Coprime q₁ q₂ →
        Cubes q₀ q₁ q₂ z′ → NewSol z
core′ {x} {y} {u} {z} {z′} {q₀} {q₁} {q₂} cop z≢0 ez eq h₀ h₁ h₂ lq₀ cop₁₂ C = record
  { a = a ; b = b ; c = V ⊗ c ; W = W ; cop = copbc ; uW = uW ; a≢0 = a≢0
  ; la = la ; eq = eq′ ; sm = sm }
  where
  module Qs = Eisenstein.Quotients Eisenstein.cancel-lam x y q₀ q₁ q₂ h₀ h₁ h₂
  xe : x ≋ lam ⊗ q₀ ⊕ ⊖ y
  xe = Qs.x-eq
  open Cubes C
  rel : (q₀ ⊕ ω ⊗ q₁) ⊕ (ω ⊗ ω) ⊗ q₂ ≋ zeroQ
  rel = relation {x} {y} {q₀} {q₁} {q₂} h₀ h₁ h₂
  hyp : (η₀ ⊗ cb a ⊕ (ω ⊗ η₁) ⊗ cb b) ⊕ ((ω ⊗ ω) ⊗ η₂) ⊗ cb c ≋ zeroQ
  hyp = RR.trans {(η₀ ⊗ cb a ⊕ (ω ⊗ η₁) ⊗ cb b) ⊕ ((ω ⊗ ω) ⊗ η₂) ⊗ cb c}
                 {(q₀ ⊕ ω ⊗ q₁) ⊕ (ω ⊗ ω) ⊗ q₂} {zeroQ}
    (+c {η₀ ⊗ cb a ⊕ (ω ⊗ η₁) ⊗ cb b} {q₀ ⊕ ω ⊗ q₁} {((ω ⊗ ω) ⊗ η₂) ⊗ cb c} {(ω ⊗ ω) ⊗ q₂}
        (+c {η₀ ⊗ cb a} {q₀} {(ω ⊗ η₁) ⊗ cb b} {ω ⊗ q₁}
            (RR.trans (RR.*-comm η₀ (cb a)) (RR.sym e₀)) (twist ω η₁ (cb b) q₁ e₁))
        (twist (ω ⊗ ω) η₂ (cb c) q₂ e₂))
    rel
  i : Q
  i = CP.Unit.inv u₁
  R3 : cb b ⊕ (ω ⊗ (η₂ ⊗ i)) ⊗ cb c ≋ (⊖ (η₀ ⊗ ((ω ⊗ ω) ⊗ i))) ⊗ cb a
  R3 = Eisenstein.rearrange η₀ η₁ η₂ i (cb a) (cb b) (cb c) (CP.Unit.inv-η u₁) hyp
  V W : Q
  V = ω ⊗ (η₂ ⊗ i)
  W = ⊖ (η₀ ⊗ ((ω ⊗ ω) ⊗ i))
  uV : CP.Unit V
  uV = unit-mul {ω} {η₂ ⊗ i} unit-ω (unit-mul {η₂} {i} u₂ (unit-sym {η₁} u₁))
  uW : CP.Unit W
  uW = unit-neg {η₀ ⊗ ((ω ⊗ ω) ⊗ i)} (unit-mul {η₀} {(ω ⊗ ω) ⊗ i} u₀ (unit-mul {ω ⊗ ω} {i} unit-ω² (unit-sym {η₁} u₁)))
  -- λ-divisibility
  lq₀′ : LamDivides (cb a ⊗ η₀)
  lq₀′ = lam-resp lq₀ e₀
  la : LamDivides a
  la = lam-cb-inv a (lam-unit-cancel u₀ lq₀′)
  ly→⊥ : LamDivides y → ⊥
  ly→⊥ ly = lam-common cop (lam-resp (lam-⊕ (lam-mulʳ lam-self q₀) (lam-⊖ ly)) (RR.sym xe)) ly
  lb→ly : LamDivides b → LamDivides y
  lb→ly lb = lam-resp (lam-⊕ lq₀ (lam-⊖ lq₁)) Qs.q₀-q₁
    where lq₁ : LamDivides q₁
          lq₁ = lam-resp (lam-mulʳ (lam-cb lb) η₁) (RR.sym e₁)
  lc→ly : LamDivides c → LamDivides y
  lc→ly lc = lam-resp (lam-mulˡ (lam-⊕ lq₀ (lam-⊖ lq₂)) (⊖ ω))
               (RR.trans (*c (rf (⊖ ω)) Qs.q₀-q₂) (ω-aux₁ y))
    where lq₂ : LamDivides q₂
          lq₂ = lam-resp (lam-mulʳ (lam-cb lc) η₂) (RR.sym e₂)
  rb : Div3 (cb b ⊕ ⊖ one′) ⊎ Div3 (cb b ⊕ ⊖ minus-one′)
  rb = unit-residue b (λ lb → ly→⊥ (lb→ly lb))
  rc : Div3 (cb c ⊕ ⊖ one′) ⊎ Div3 (cb c ⊕ ⊖ minus-one′)
  rc = unit-residue c (λ lc → ly→⊥ (lc→ly lc))
  dA : Div3 (cb a)
  dA = Div3-resp (cube≋cb a) (cube-lam a la)
  Vpm : V ≋ one′ ⊎ V ≋ minus-one′
  Vpm = V-pm {cb a} {cb b} {cb c} {V} {W} uV dA rb rc R3
  VV : V ⊗ V ≋ oneQ
  VV = V-sq Vpm
  cbV : cb V ≋ V
  cbV = cb-sq V VV
  eq′ : cb b ⊕ cb (V ⊗ c) ≋ W ⊗ cb a
  eq′ = RR.trans (+cl (cb b) (RR.trans (cb-mul V c) (*c cbV (rf (cb c))))) R3
  copbc : CP.Coprime b (V ⊗ c)
  copbc = cop-unit-right (cop-roots (cop-resp cop₁₂ e₁ e₂)) uV
  -- a ≠ 0 and the size
  z′≢0 : ¬ z′ ≋ zeroQ
  z′≢0 h = z≢0 (RR.trans (RR.sym ez) (RR.trans (*c h (rf lam)) (RR.zeroˡ lam)))
  a≢0 : ¬ a ≋ zeroQ
  a≢0 h = cb≢0 z′≢0 (RR.trans cz (RR.trans (*c (cb-cong h) (rf R)) (RR.zeroˡ R)))
  pos : 0 ℕ.< size z′
  pos = ℕP.n≢0⇒n>0 (λ s → z′≢0 (size-zero z′ s))
  dvd : size a ℕ.* (size a ℕ.* size a) ℕD.∣ size z′ ℕ.* (size z′ ℕ.* size z′)
  dvd = ℕD.divides (size R) (trans (sym (Eisenstein.size-cube z′))
          (trans (Eisenstein.size-cong cz) (trans (Eisenstein.size-mul (cb a) R)
          (trans (cong (ℕ._* size R) (Eisenstein.size-cube a)) (ℕP.*-comm _ (size R))))))
  sm : size a ℕ.< size z
  sm = subst (size a ℕ.<_) (sym (Eisenstein.size-cong (RR.trans (RR.sym ez) (RR.*-comm z′ lam))))
         (Eisenstein.descent-size a z′ pos dvd)

core : ∀ {x y u z q₀ q₁ q₂} → CP.Coprime x y → CP.Unit u → ¬ z ≋ zeroQ → LamDivides z →
       cb x ⊕ cb y ≋ u ⊗ cb z → x ⊕ y ≋ lam ⊗ q₀ → x ⊕ ω ⊗ y ≋ lam ⊗ q₁ →
       x ⊕ (ω ⊗ ω) ⊗ y ≋ lam ⊗ q₂ → LamDivides q₀ → NewSol z
core {x} {y} {u} {z} {q₀} {q₁} {q₂} cop uu z≢0 (z′ , ez) eq h₀ h₁ h₂ lq₀ =
  core′ {x} {y} {u} {z} {z′} {q₀} {q₁} {q₂} cop z≢0 ez eq h₀ h₁ h₂ lq₀ P.cop₁₂
    (cubes {q₀} {q₁} {q₂} {u} {z′} uu P.cop₀₁ P.cop₀₂ P.cop₁₂
       (product-eq {x} {y} {u} {z} {z′} {q₀} {q₁} {q₂} eq ez h₀ h₁ h₂))
  where
  module Qs = Eisenstein.Quotients Eisenstein.cancel-lam x y q₀ q₁ q₂ h₀ h₁ h₂
  module P = Pairwise {x} {y} {q₀} {q₁} {q₂} cop Qs.x-eq Qs.q₀-q₁ Qs.q₀-q₂ Qs.q₁-q₂

------------------------------------------------------------------------
-- Rotation of the three quotients and the step

-- the data x + ω^i y = λ q_i
D : Q → Q → Q → Q → Q → Set
D x y q₀ q₁ q₂ = (x ⊕ y ≋ lam ⊗ q₀) × (x ⊕ ω ⊗ y ≋ lam ⊗ q₁) × (x ⊕ (ω ⊗ ω) ⊗ y ≋ lam ⊗ q₂)

ω³y : ∀ y → (ω ⊗ ω) ⊗ (ω ⊗ y) ≋ y
ω³y y = begin
  (ω ⊗ ω) ⊗ (ω ⊗ y)   ≈⟨ RR.sym (RR.*-assoc (ω ⊗ ω) ω y) ⟩
  ((ω ⊗ ω) ⊗ ω) ⊗ y   ≈⟨ *c {(ω ⊗ ω) ⊗ ω} {oneQ} {y} {y}
                              (RR.trans (RR.*-assoc ω ω ω) Eisenstein.cube-one) (rf y) ⟩
  oneQ ⊗ y            ≈⟨ RR.*-identityˡ y ⟩
  y                   ∎

-- replacing y by ωy rotates (q₀, q₁, q₂) to (q₁, q₂, q₀)
rotate : ∀ {x y q₀ q₁ q₂} → D x y q₀ q₁ q₂ → D x (ω ⊗ y) q₁ q₂ q₀
rotate {x} {y} (h₀ , h₁ , h₂) =
  h₁ , RR.trans (+cl x (RR.sym (RR.*-assoc ω ω y))) h₂ , RR.trans (+cl x (ω³y y)) h₀

rotate-prem : ∀ {x y u z} → CP.Coprime x y → cb x ⊕ cb y ≋ u ⊗ cb z →
              CP.Coprime x (ω ⊗ y) × (cb x ⊕ cb (ω ⊗ y) ≋ u ⊗ cb z)
rotate-prem {x} {y} {u} {z} cop eq = cop-unit-right cop unit-ω ,
  RR.trans (+cl (cb x) (begin
      cb (ω ⊗ y)       ≈⟨ cb-mul ω y ⟩
      cb ω ⊗ cb y      ≈⟨ *c {cb ω} {oneQ} {cb y} {cb y} Eisenstein.cube-one (rf (cb y)) ⟩
      oneQ ⊗ cb y      ≈⟨ RR.*-identityˡ (cb y) ⟩
      cb y             ∎)) eq

core-D : ∀ {x y u z q₀ q₁ q₂} → CP.Coprime x y → CP.Unit u → ¬ z ≋ zeroQ → LamDivides z →
         cb x ⊕ cb y ≋ u ⊗ cb z → D x y q₀ q₁ q₂ → LamDivides q₀ → NewSol z
core-D {x} {y} {u} {z} {q₀} {q₁} {q₂} cop uu z≢0 lz eq (h₀ , h₁ , h₂) l = core {x} {y} {u} {z} {q₀} {q₁} {q₂} cop uu z≢0 lz eq h₀ h₁ h₂ l

-- λ ∤ y when x, y are coprime and λ ∣ x + y
not-lam-y : ∀ {x y q₀ q₁ q₂} → CP.Coprime x y → D x y q₀ q₁ q₂ → LamDivides y → ⊥
not-lam-y {x} {y} {q₀} {q₁} {q₂} cop (h₀ , h₁ , h₂) ly = lam-common cop
  (lam-resp (lam-⊕ (lam-mulʳ lam-self q₀) (lam-⊖ ly)) (RR.sym xe)) ly
  where
  xe : x ≋ lam ⊗ q₀ ⊕ ⊖ y
  xe = Eisenstein.Quotients.x-eq Eisenstein.cancel-lam x y q₀ q₁ q₂ h₀ h₁ h₂

Triple : Q → Q → Set
Triple x y = Σ Q λ q₀ → Σ Q λ q₁ → Σ Q λ q₂ → D x y q₀ q₁ q₂

lam-data : ∀ {x y u z} → cb x ⊕ cb y ≋ u ⊗ cb z → LamDivides z → Triple x y
lam-data {x} {y} {u} {z} eq lz = go (quot (lam-sum {x} {y} {u} {z} eq lz))
  where
  l₀ : LamDivides (x ⊕ y)
  l₀ = lam-sum {x} {y} {u} {z} eq lz
  go : (Σ Q λ q → x ⊕ y ≋ lam ⊗ q) → Triple x y
  go (q₀ , h₀) = go₁ q₀ h₀ (quot (lam-ωy {x} {y} l₀))
    where
    go₁ : ∀ q₀ → x ⊕ y ≋ lam ⊗ q₀ → (Σ Q λ q → x ⊕ ω ⊗ y ≋ lam ⊗ q) → Triple x y
    go₁ q₀ h₀ (q₁ , h₁) = go₂ q₀ h₀ q₁ h₁ (quot (lam-ω²y {x} {y} l₀))
      where
      go₂ : ∀ q₀ → x ⊕ y ≋ lam ⊗ q₀ → ∀ q₁ → x ⊕ ω ⊗ y ≋ lam ⊗ q₁ →
            (Σ Q λ q → x ⊕ (ω ⊗ ω) ⊗ y ≋ lam ⊗ q) → Triple x y
      go₂ q₀ h₀ q₁ h₁ (q₂ , h₂) = q₀ , q₁ , q₂ , h₀ , h₁ , h₂

step-D : ∀ {x y u z q₀ q₁ q₂} → CP.Coprime x y → CP.Unit u → ¬ z ≋ zeroQ → LamDivides z →
         cb x ⊕ cb y ≋ u ⊗ cb z → D x y q₀ q₁ q₂ → NewSol z
step-D {x} {y} {u} {z} {q₀} {q₁} {q₂} cop uu z≢0 lz eq d@(h₀ , h₁ , h₂) =
  pick (one-of-three {q₀} {q₁} {q₂} {y} Qs.q₀-q₁ Qs.q₀-q₂ (not-lam-y {x} {y} {q₀} {q₁} {q₂} cop d))
  where
  module Qs = Eisenstein.Quotients Eisenstein.cancel-lam x y q₀ q₁ q₂ h₀ h₁ h₂
  p₁ : CP.Coprime x (ω ⊗ y) × (cb x ⊕ cb (ω ⊗ y) ≋ u ⊗ cb z)
  p₁ = rotate-prem {x} {y} {u} {z} cop eq
  p₂ : CP.Coprime x (ω ⊗ (ω ⊗ y)) × (cb x ⊕ cb (ω ⊗ (ω ⊗ y)) ≋ u ⊗ cb z)
  p₂ = rotate-prem {x} {ω ⊗ y} {u} {z} (proj₁ p₁) (proj₂ p₁)
  pick : LamDivides q₀ ⊎ (LamDivides q₁ ⊎ LamDivides q₂) → NewSol z
  pick (inj₁ l) = core-D {x} {y} {u} {z} {q₀} {q₁} {q₂} cop uu z≢0 lz eq d l
  pick (inj₂ (inj₁ l)) = core-D {x} {ω ⊗ y} {u} {z} {q₁} {q₂} {q₀} (proj₁ p₁) uu z≢0 lz (proj₂ p₁)
    (rotate {x} {y} {q₀} {q₁} {q₂} d) l
  pick (inj₂ (inj₂ l)) = core-D {x} {ω ⊗ (ω ⊗ y)} {u} {z} {q₂} {q₀} {q₁} (proj₁ p₂) uu z≢0 lz (proj₂ p₂)
    (rotate {x} {ω ⊗ y} {q₁} {q₂} {q₀} (rotate {x} {y} {q₀} {q₁} {q₂} d)) l

step : ∀ {x y u z} → CP.Coprime x y → CP.Unit u → ¬ z ≋ zeroQ → LamDivides z →
       cb x ⊕ cb y ≋ u ⊗ cb z → NewSol z
step {x} {y} {u} {z} cop uu z≢0 lz eq = go (lam-data {x} {y} {u} {z} eq lz)
  where
  go : Triple x y → NewSol z
  go (q₀ , q₁ , q₂ , d) = step-D {x} {y} {u} {z} {q₀} {q₁} {q₂} cop uu z≢0 lz eq d
