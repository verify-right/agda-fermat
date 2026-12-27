------------------------------------------------------------------------
-- Tools for the Eisenstein descent for x³ + y³ = u z³
--
-- Collects, for ℤ[ω] (ω² = −1 − ω, λ = 1 − ω), the facts the descent
-- `NumberTheory.EisensteinDescent` needs besides the identities of
-- `NumberTheory.EisensteinCubeIdentities`:
--
--   * cancellation of non-zero factors and gcd certificates, so that
--     `Algebra.CoprimePower.coprime-power` applies (`copow`);
--   * cubes x(xx), cb (xy) = cb x · cb y, and `cb v = v` for v² = 1;
--   * units: products, inverses, negatives, ω and ω²;
--   * coprimality: a divisor of a coprime element is coprime
--     (`cop-divisor`), multiplication by a unit (`cop-unit-right`),
--     and λ cannot divide two coprime elements (`lam-common`);
--   * λ-divisibility is closed under sums, negatives and products;
--   * divisibility by 3 coordinatewise (`Div3`) is an ideal
--     (`Div3-⊕`, `Div3-⊖`, `Div3-⊗`), and `unit-mod3` computes the unit
--     in b³ + v c³ = w a³ modulo 3;
--   * residues in ℤ/3: a non-zero residue is ±1 (`nonzero-mod3`), and if
--     3 ∤ c then 3 divides one of a, a − c, a − c − d for d ≡ c
--     (`three-ways-d`); `one-of-three` applies this to q₀, q₁, q₂.
--
-- The integer identities `cube-minus`, `triple-law`, `shift-law`,
-- `omega-law` are proved by `solve-∀` (four small ring identities over ℤ);
-- all identities in ℤ[ω] are proved by explicit equational reasoning.
--
-- Reference: K. Ireland and M. Rosen, "A Classical Introduction to Modern
-- Number Theory", 2nd ed., Chapter 17 (Fermat's equation for exponent 3;
-- check exact section).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module NumberTheory.EisensteinDescentSetup where

open import Algebra using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; _+_; _-_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Integer.Divisibility.Signed as S
import Data.Nat.Base as ℕ
import Data.Nat.Divisibility as ℕD
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×-dec_)

open import Algebra.CoprimePowerInteger using (cancelZ)
open import NumberTheory.EisensteinDivision using (module E)
open E using (Q; _+ω_; re; im; _⊗_; _⊕_; ⊖_; zeroQ; oneQ; _≋_; orderRing)
open import NumberTheory.EisensteinGCD using (size; size-zero; norm-size; divide)
open import NumberTheory.EisensteinCubeIdentities using (module Toolkit; module Eisenstein)
open import NumberTheory.EisensteinResidue

module RR = CommutativeRing orderRing
module T = Toolkit orderRing
import Algebra.CoprimePower orderRing as CP
import Algebra.EuclideanDomain orderRing as ED
open import Algebra.EuclideanBridge orderRing using (euclidean-from-size)
import Algebra.Properties.AbelianGroup RR.+-abelianGroup as AG
open import Algebra.Properties.CommutativeSemigroup RR.*-commutativeSemigroup
  using () renaming (medial to *-medial)
open import Relation.Binary.Reasoning.Setoid RR.setoid

open Eisenstein using (ω)

-- Congruence helpers stated directly on `_⊗_` and `_⊕_`, so that
-- unification is first-order.
rf : ∀ x → x ≋ x
rf x = RR.refl {x}

*c : ∀ {a b c d} → a ≋ b → c ≋ d → a ⊗ c ≋ b ⊗ d
*c {a} {b} {c} {d} p q = RR.*-cong {a} {b} {c} {d} p q

+c : ∀ {a b c d} → a ≋ b → c ≋ d → a ⊕ c ≋ b ⊕ d
+c {a} {b} {c} {d} p q = RR.+-cong {a} {b} {c} {d} p q

+cl : ∀ x {b c} → b ≋ c → x ⊕ b ≋ x ⊕ c
+cl x {b} {c} p = RR.+-cong {x} {x} {b} {c} (RR.refl {x}) p

+cr : ∀ {a b} y → a ≋ b → a ⊕ y ≋ b ⊕ y
+cr {a} {b} y p = RR.+-cong {a} {b} {y} {y} p (RR.refl {y})

------------------------------------------------------------------------
-- Cancellation, zero test, gcd, and `coprime-power` for ℤ[ω]

-- (n + 0ω)(d₁ + d₂ω) = n d₁ + n d₂ ω
scalar-mul : ∀ n d₁ d₂ → (n +ω + 0) ⊗ (d₁ +ω d₂) ≋ ((n * d₁) +ω (n * d₂))
scalar-mul n d₁ d₂ = ℤP.+-identityʳ (n * d₁) ,
  trans (ℤP.+-identityʳ (n * d₂ + + 0)) (ℤP.+-identityʳ (n * d₂))

norm≢0 : ∀ g → ¬ g ≋ zeroQ → E.norm g ≢ + 0
norm≢0 g g≢0 h = g≢0 (size-zero g (ℤP.+-injective (trans (sym (norm-size g)) h)))

-- g x = g y and g ≠ 0 give x = y: multiply by conj g, then by N g ∈ ℤ.
cancelE : ∀ {g x y} → ¬ g ≋ zeroQ → g ⊗ x ≋ g ⊗ y → x ≋ y
cancelE {g} {x₁ +ω x₂} {y₁ +ω y₂} g≢0 e = cancelZ nz (proj₁ eq) , cancelZ nz (proj₂ eq)
  where
  N : ℤ
  N = E.norm g
  nz : N ≢ + 0
  nz = norm≢0 g g≢0
  lift : ∀ w → (N +ω + 0) ⊗ w ≋ E.conj g ⊗ (g ⊗ w)
  lift w = begin
    (N +ω + 0) ⊗ w            ≈⟨ *c (RR.sym (E.conj-norm g)) (rf _) ⟩
    (g ⊗ E.conj g) ⊗ w        ≈⟨ *c (RR.*-comm g (E.conj g)) (rf _) ⟩
    (E.conj g ⊗ g) ⊗ w        ≈⟨ RR.*-assoc (E.conj g) g w ⟩
    E.conj g ⊗ (g ⊗ w)        ∎
  eq : ((N * x₁) +ω (N * x₂)) ≋ ((N * y₁) +ω (N * y₂))
  eq = begin
    (N * x₁) +ω (N * x₂)        ≈⟨ RR.sym (scalar-mul N x₁ x₂) ⟩
    (N +ω + 0) ⊗ (x₁ +ω x₂)     ≈⟨ lift (x₁ +ω x₂) ⟩
    E.conj g ⊗ (g ⊗ (x₁ +ω x₂)) ≈⟨ *c (rf (E.conj g)) e ⟩
    E.conj g ⊗ (g ⊗ (y₁ +ω y₂)) ≈⟨ RR.sym (lift (y₁ +ω y₂)) ⟩
    (N +ω + 0) ⊗ (y₁ +ω y₂)     ≈⟨ scalar-mul N y₁ y₂ ⟩
    (N * y₁) +ω (N * y₂)        ∎

zero?E : ∀ x → Dec (x ≋ zeroQ)
zero?E x = (re x ℤP.≟ + 0) ×-dec (im x ℤP.≟ + 0)

-- The extended Euclidean algorithm of ℤ[ω] in the form of `CP.GCD`.
gcdE : ∀ a b → CP.GCD a b
gcdE = ED.gcd-cert (euclidean-from-size size size-zero divide Eisenstein.size-cong refl)

-- A product a·b = c³ of coprime elements: a = d³ η with η a unit.
copow : ∀ a b c → CP.Coprime a b → a ⊗ b ≋ CP.pow c 3 →
        Σ Q λ d → Σ Q λ η → CP.Unit η × (a ≋ CP.pow d 3 ⊗ η)
copow a b c cop e = CP.coprime-power zero?E cancelE gcdE a b c 2 cop e

------------------------------------------------------------------------
-- Cubes

cb : Q → Q
cb x = x ⊗ (x ⊗ x)

pow3 : ∀ x → CP.pow x 3 ≋ cb x
pow3 x = *c (rf x) (*c (rf x) (RR.*-identityʳ x))

-- `cube` of `NumberTheory.EisensteinResidue` is (t t) t.
cube≋cb : ∀ t → cube t ≋ cb t
cube≋cb t = RR.*-assoc t t t

cb-cong : ∀ {x y} → x ≋ y → cb x ≋ cb y
cb-cong e = *c e (*c e e)

cb-mul : ∀ x y → cb (x ⊗ y) ≋ cb x ⊗ cb y
cb-mul x y = begin
  (x ⊗ y) ⊗ ((x ⊗ y) ⊗ (x ⊗ y))  ≈⟨ *c (rf (x ⊗ y)) (T.m3 x x y) ⟩
  (x ⊗ y) ⊗ ((x ⊗ x) ⊗ (y ⊗ y))  ≈⟨ *-medial x y (x ⊗ x) (y ⊗ y) ⟩
  (x ⊗ (x ⊗ x)) ⊗ (y ⊗ (y ⊗ y))  ∎

-- v² = 1 gives v³ = v.
cb-sq : ∀ v → v ⊗ v ≋ oneQ → cb v ≋ v
cb-sq v e = RR.trans (*c (rf v) e) (RR.*-identityʳ v)

------------------------------------------------------------------------
-- Units

unit-mul : ∀ {a b} → CP.Unit a → CP.Unit b → CP.Unit (a ⊗ b)
unit-mul {a} {b} ua ub = record
  { inv = CP.Unit.inv ua ⊗ CP.Unit.inv ub
  ; inv-η = begin
      (a ⊗ b) ⊗ (CP.Unit.inv ua ⊗ CP.Unit.inv ub)
        ≈⟨ *-medial a b (CP.Unit.inv ua) (CP.Unit.inv ub) ⟩
      (a ⊗ CP.Unit.inv ua) ⊗ (b ⊗ CP.Unit.inv ub)
        ≈⟨ *c (CP.Unit.inv-η ua) (CP.Unit.inv-η ub) ⟩
      oneQ ⊗ oneQ
        ≈⟨ RR.*-identityˡ oneQ ⟩
      oneQ ∎ }

unit-sym : ∀ {a} (u : CP.Unit a) → CP.Unit (CP.Unit.inv u)
unit-sym {a} u = record { inv = a ; inv-η = RR.trans (RR.*-comm _ a) (CP.Unit.inv-η u) }

neg-mul : ∀ x y → ⊖ x ⊗ ⊖ y ≋ x ⊗ y
neg-mul x y = begin
  ⊖ x ⊗ ⊖ y       ≈⟨ RR.sym (T.-‿distribˡ-* x (⊖ y)) ⟩
  ⊖ (x ⊗ ⊖ y)     ≈⟨ RR.-‿cong (RR.sym (T.-‿distribʳ-* x y)) ⟩
  ⊖ (⊖ (x ⊗ y))   ≈⟨ AG.⁻¹-involutive (x ⊗ y) ⟩
  x ⊗ y           ∎

unit-neg : ∀ {a} → CP.Unit a → CP.Unit (⊖ a)
unit-neg {a} u = record
  { inv = ⊖ CP.Unit.inv u
  ; inv-η = RR.trans (neg-mul a (CP.Unit.inv u)) (CP.Unit.inv-η u) }

unit-ω : CP.Unit ω
unit-ω = record { inv = ω ⊗ ω ; inv-η = Eisenstein.cube-one }

unit-ω² : CP.Unit (ω ⊗ ω)
unit-ω² = record { inv = ω ; inv-η = RR.trans (RR.*-assoc ω ω ω) Eisenstein.cube-one }

------------------------------------------------------------------------
-- Coprimality

cop-resp : ∀ {a a′ b b′} → CP.Coprime a b → a ≋ a′ → b ≋ b′ → CP.Coprime a′ b′
cop-resp (s , t , e) ea eb =
  s , t , RR.trans (+c (*c (rf s) (RR.sym ea)) (*c (rf t) (RR.sym eb))) e

-- A divisor of an element coprime to y is coprime to y.
cop-divisor : ∀ {a k y} → CP.Coprime (a ⊗ k) y → CP.Coprime a y
cop-divisor {a} {k} {y} (s , t , e) = (s ⊗ k) , t , (begin
  (s ⊗ k) ⊗ a ⊕ t ⊗ y    ≈⟨ +cr (t ⊗ y) (RR.trans (RR.*-assoc s k a) (*c (rf s) (RR.*-comm k a))) ⟩
  s ⊗ (a ⊗ k) ⊕ t ⊗ y    ≈⟨ e ⟩
  oneQ                   ∎)

cop-unit-right : ∀ {b c v} → CP.Coprime b c → CP.Unit v → CP.Coprime b (v ⊗ c)
cop-unit-right {b} {c} {v} (s , t , e) u = s , (t ⊗ w) , (begin
  s ⊗ b ⊕ (t ⊗ w) ⊗ (v ⊗ c)  ≈⟨ +cl (s ⊗ b) (RR.*-assoc t w (v ⊗ c)) ⟩
  s ⊗ b ⊕ t ⊗ (w ⊗ (v ⊗ c))  ≈⟨ +cl (s ⊗ b) (*c (rf t) (RR.sym (RR.*-assoc w v c))) ⟩
  s ⊗ b ⊕ t ⊗ ((w ⊗ v) ⊗ c)  ≈⟨ +cl (s ⊗ b) (*c (rf t) (*c (RR.trans (RR.*-comm w v) (CP.Unit.inv-η u)) (rf c))) ⟩
  s ⊗ b ⊕ t ⊗ (oneQ ⊗ c)     ≈⟨ +cl (s ⊗ b) (*c (rf t) (RR.*-identityˡ c)) ⟩
  s ⊗ b ⊕ t ⊗ c              ≈⟨ e ⟩
  oneQ                       ∎)
  where w = CP.Unit.inv u

------------------------------------------------------------------------
-- Divisibility by λ

lam-resp : ∀ {s t} → LamDivides s → s ≋ t → LamDivides t
lam-resp (q , e) st = q , RR.trans e st

lam-self : LamDivides lam
lam-self = oneQ , RR.*-identityˡ lam

lam-⊕ : ∀ {s t} → LamDivides s → LamDivides t → LamDivides (s ⊕ t)
lam-⊕ (q , e) (r , f) = (q ⊕ r) , RR.trans (RR.distribʳ lam q r) (+c e f)

lam-⊖ : ∀ {s} → LamDivides s → LamDivides (⊖ s)
lam-⊖ (q , e) = ⊖ q , RR.trans (RR.sym (T.-‿distribˡ-* q lam)) (RR.-‿cong e)

lam-mulʳ : ∀ {s} → LamDivides s → ∀ t → LamDivides (s ⊗ t)
lam-mulʳ {s} (q , e) t = (q ⊗ t) , (begin
  (q ⊗ t) ⊗ lam   ≈⟨ RR.*-assoc q t lam ⟩
  q ⊗ (t ⊗ lam)   ≈⟨ RR.sym (T.m2 q t lam) ⟩
  (q ⊗ lam) ⊗ t   ≈⟨ *c e (rf _) ⟩
  s ⊗ t           ∎)

lam-mulˡ : ∀ {s} → LamDivides s → ∀ t → LamDivides (t ⊗ s)
lam-mulˡ d t = lam-resp (lam-mulʳ d t) (RR.*-comm _ t)

lam-cb : ∀ {t} → LamDivides t → LamDivides (cb t)
lam-cb {t} d = lam-mulʳ d (t ⊗ t)

-- λ is prime: λ ∣ t³ gives λ ∣ t.
lam-cb-inv : ∀ t → LamDivides (cb t) → LamDivides t
lam-cb-inv t d with lam-prime t (t ⊗ t) d
... | inj₁ h = h
... | inj₂ h with lam-prime t t h
...   | inj₁ h′ = h′
...   | inj₂ h′ = h′

not3∣1 : ¬ (+ 3 S.∣ + 1)
not3∣1 h with ℕD.∣1⇒≡1 (S.∣⇒∣ᵤ h)
... | ()

¬lam-one : ¬ LamDivides oneQ
¬lam-one d = not3∣1 (lam⇒ρ oneQ d)

-- λ divides no two coprime elements.
lam-common : ∀ {a b} → CP.Coprime a b → LamDivides a → LamDivides b → ⊥
lam-common (s , t , e) da db =
  ¬lam-one (lam-resp (lam-⊕ (lam-mulˡ da s) (lam-mulˡ db t)) e)

------------------------------------------------------------------------
-- Divisibility by 3 in both coordinates

Div3-resp : ∀ {x y} → x ≋ y → Div3 x → Div3 y
Div3-resp (p , q) (a , b) = subst (+ 3 S.∣_) p a , subst (+ 3 S.∣_) q b

Div3-⊕ : ∀ {x y} → Div3 x → Div3 y → Div3 (x ⊕ y)
Div3-⊕ {a +ω b} {a′ +ω b′} (p , q) (p′ , q′) = S.∣m∣n⇒∣m+n p p′ , S.∣m∣n⇒∣m+n q q′

Div3-⊖ : ∀ {x} → Div3 x → Div3 (⊖ x)
Div3-⊖ {a +ω b} (p , q) = S.∣m⇒∣-m p , S.∣m⇒∣-m q

Div3-⊗ : ∀ s {t} → Div3 t → Div3 (s ⊗ t)
Div3-⊗ (p +ω q) {r +ω w} (dr , dw) =
  S.∣m∣n⇒∣m-n (S.∣n⇒∣m*n p dr) (S.∣n⇒∣m*n (+ 1) (S.∣n⇒∣m*n q dw)) ,
  S.∣m∣n⇒∣m+n (S.∣m∣n⇒∣m+n (S.∣n⇒∣m*n p dw) (S.∣n⇒∣m*n q dr))
              (S.∣n⇒∣m*n (- + 1) (S.∣n⇒∣m*n q dw))

-- From b³ + v c³ = w a³ with 3 ∣ a³, b³ ≡ εb, c³ ≡ εc (εc² = 1):
-- v ≡ −εb εc (mod 3).  (v + εb εc = εc·(εb + v εc) and
-- εb + v εc = w a³ − (b³ − εb) − v (c³ − εc).)
unit-mod3 : ∀ {A B C V W eb ec} → Div3 A → Div3 (B ⊕ ⊖ eb) → Div3 (C ⊕ ⊖ ec) →
            B ⊕ V ⊗ C ≋ W ⊗ A → ec ⊗ ec ≋ oneQ → Div3 (V ⊕ eb ⊗ ec)
unit-mod3 {A} {B} {C} {V} {W} {eb} {ec} dA d1 d2 e ecsq =
  Div3-resp (RR.sym fin) (Div3-⊗ ec (Div3-resp X≈ dX))
  where
  dX : Div3 (((W ⊗ A) ⊕ ⊖ (B ⊕ ⊖ eb)) ⊕ ⊖ (V ⊗ (C ⊕ ⊖ ec)))
  dX = Div3-⊕ (Div3-⊕ (Div3-⊗ W dA) (Div3-⊖ d1)) (Div3-⊖ (Div3-⊗ V d2))
  X≈ : ((W ⊗ A) ⊕ ⊖ (B ⊕ ⊖ eb)) ⊕ ⊖ (V ⊗ (C ⊕ ⊖ ec)) ≋ eb ⊕ V ⊗ ec
  X≈ = begin
    ((W ⊗ A) ⊕ ⊖ (B ⊕ ⊖ eb)) ⊕ ⊖ (V ⊗ (C ⊕ ⊖ ec))
      ≈⟨ +c (+cr (⊖ (B ⊕ ⊖ eb)) (RR.sym e)) (RR.-‿cong (T.sub-distribˡ V C ec)) ⟩
    ((B ⊕ V ⊗ C) ⊕ ⊖ (B ⊕ ⊖ eb)) ⊕ ⊖ (V ⊗ C ⊕ ⊖ (V ⊗ ec))
      ≈⟨ +cr (⊖ (V ⊗ C ⊕ ⊖ (V ⊗ ec))) (T.diff B (V ⊗ C) (⊖ eb)) ⟩
    (V ⊗ C ⊕ ⊖ (⊖ eb)) ⊕ ⊖ (V ⊗ C ⊕ ⊖ (V ⊗ ec))
      ≈⟨ +cr (⊖ (V ⊗ C ⊕ ⊖ (V ⊗ ec))) (+cl (V ⊗ C) (AG.⁻¹-involutive eb)) ⟩
    (V ⊗ C ⊕ eb) ⊕ ⊖ (V ⊗ C ⊕ ⊖ (V ⊗ ec))
      ≈⟨ T.diff (V ⊗ C) eb (⊖ (V ⊗ ec)) ⟩
    eb ⊕ ⊖ (⊖ (V ⊗ ec))
      ≈⟨ +cl eb (AG.⁻¹-involutive (V ⊗ ec)) ⟩
    eb ⊕ V ⊗ ec ∎
  fin : V ⊕ eb ⊗ ec ≋ ec ⊗ (eb ⊕ V ⊗ ec)
  fin = RR.sym (begin
    ec ⊗ (eb ⊕ V ⊗ ec)        ≈⟨ RR.distribˡ ec eb (V ⊗ ec) ⟩
    ec ⊗ eb ⊕ ec ⊗ (V ⊗ ec)   ≈⟨ +c (RR.*-comm ec eb) (T.m1 V ec ec) ⟩
    eb ⊗ ec ⊕ V ⊗ (ec ⊗ ec)   ≈⟨ +cl (eb ⊗ ec) (RR.trans (*c (rf V) ecsq) (RR.*-identityʳ V)) ⟩
    eb ⊗ ec ⊕ V               ≈⟨ RR.+-comm (eb ⊗ ec) V ⟩
    V ⊕ eb ⊗ ec              ∎)
