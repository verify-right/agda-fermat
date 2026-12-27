{-# OPTIONS --safe --without-K #-}
------------------------------------------------------------------------
-- Fermat's Last Theorem for exponent 3: reduction to coprime solutions
-- with 3 ∣ z
--
-- Module parameter (the descent, proved elsewhere):
--
--   Coprime3-div3 : x, y coprime, x, y, z ≠ 0, 3 ∣ z  ⇒  x³ + y³ ≠ z³.
--
-- Consequences, for integers x, y, z ≠ 0:
--
--   `three-divides-one`: x³ + y³ = z³ ⇒ 3 divides x, y or z.
--   `coprime3`:          Coprime x y  ⇒  x³ + y³ ≠ z³.
--   `fermat-three`:      x³ + y³ ≠ z³.
--   `fermat-three-mul`:  x^(3(k+1)) + y^(3(k+1)) ≠ z^(3(k+1)).
--
-- Proof.
--  0. (`cube-mod9`, in `NumberTheory.CubeAlgebra`) (r + 3q)³ = r³ + 9·E(r,q).
--     So x³ mod 9 is r³ mod 9 for r = x mod 3, and the cubes of the residues
--     0, 1, 2 are 0, 1, 8 ≡ −1.  `residue-check` decides on the 27 residue
--     triples that r³ + s³ − t³ is not a multiple of 9 when r, s, t ≠ 0
--     (the values are 1, −6, 8, 1, 8, 1, 15, 8).
--  1. (`coprime3`) If x³ + y³ = z³ with x, y coprime, then y, z and x, z are
--     coprime too (`coprime-add`, `coprime-root`).  If 3 ∣ x, then
--     z³ + (−y)³ = x³ has 3 ∣ x in the last place; if 3 ∣ y, then
--     z³ + (−x)³ = y³ does.
--  2. (`fermat-three`) Divide by g = gcd(x, y).  Then g³ ∣ z³, so g ∣ z
--     (`NumberTheory.PowerDivides.power-divides`) and (x/g, y/g, z/g) is a
--     solution with x/g, y/g coprime.
--  3. (`fermat-three-mul`) x^(3m) = (x^m)³.
--
-- Same structure as `NumberTheory.FermatFiveReduction` and
-- `NumberTheory.FifthPowerResidues`.  The ring identities are proved by
-- explicit rewriting; no solver is used.  Ireland–Rosen, A Classical
-- Introduction to Modern Number Theory, 2nd ed., Chapter 17 (check exact
-- section).
------------------------------------------------------------------------
module NumberTheory.FermatThreeReduction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Divisibility.Signed as S using (_∣?_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (from-yes; _⊎?_; ¬?)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Algebra.CoprimePowerInteger using (gcdZ; cancelZ)
import Algebra.CoprimePower ZP.+-*-commutativeRing as CP
open CP using (Coprime; GCD)
open import NumberTheory.PowerDivides using (pow-nz; pow-mul; power-divides)
open import NumberTheory.CubeAlgebra using (cube; cube-mod9; E; interchange; cancel-mid; +-swap)

------------------------------------------------------------------------
-- Ring facts

private
  -- CP.pow x 3 = x * (x * x)
  pow3 : ∀ x → CP.pow x 3 ≡ x * (x * x)
  pow3 x = cong (x *_) (cong (x *_) (ZP.*-identityʳ x))

  -- a + b = c gives c + (−b) = a, and c + (−a) = b.
  sub-r : ∀ {a b c} → a + b ≡ c → c + - b ≡ a
  sub-r {a} {b} {c} e = trans (cong (λ w → w + - b) (sym e))
    (trans (ZP.+-assoc a b (- b)) (trans (cong (λ w → a + w) (ZP.+-inverseʳ b)) (ZP.+-identityʳ a)))

  sub-l : ∀ {a b c} → a + b ≡ c → c + - a ≡ b
  sub-l {a} {b} {c} e = sub-r {b} {a} {c} (trans (ZP.+-comm b a) e)

  neg-nz : ∀ {y} → y ≢ + 0 → - y ≢ + 0
  neg-nz {y} y≢0 e = y≢0 (trans (sym (ZP.neg-involutive y)) (cong -_ e))

  -- (−y)³ = −y³
  neg-sq : ∀ y → (- y) * (- y) ≡ y * y
  neg-sq y = trans (sym (ZP.neg-distribˡ-* y (- y))) (trans (cong -_ (sym (ZP.neg-distribʳ-* y y))) (ZP.neg-involutive (y * y)))

  pow3-neg : ∀ y → CP.pow (- y) 3 ≡ - CP.pow y 3
  pow3-neg y = trans (pow3 (- y))
    (trans (cong (λ w → (- y) * w) (neg-sq y))
      (trans (sym (ZP.neg-distribˡ-* y (y * y))) (cong -_ (sym (pow3 y)))))

------------------------------------------------------------------------
-- Coprimality of the terms of a solution

private
  -- Coprime y b gives Coprime y (b + y³).
  coprime-add : ∀ {y b} → Coprime y b → Coprime y (b + CP.pow y 3)
  coprime-add {y} {b} (s , t , e) = s + - (t * (y * y)) , t , trans lem e
    where
    X = t * (y * (y * y))
    lem : (s + - (t * (y * y))) * y + t * (b + CP.pow y 3) ≡ s * y + t * b
    lem = trans (cong₂ _+_ (ZP.*-distribʳ-+ y s (- (t * (y * y)))) (ZP.*-distribˡ-+ t b (CP.pow y 3)))
      (trans (cong₂ _+_ (cong (λ w → s * y + w) (trans (sym (ZP.neg-distribˡ-* (t * (y * y)) y)) (cong -_ pxy)))
                        (cong (λ w → t * b + w) (cong (t *_) (pow3 y))))
        (cancel-mid (s * y) (t * b) X))
      where
      pxy : (t * (y * y)) * y ≡ X
      pxy = trans (ZP.*-assoc t (y * y) y) (cong (t *_) (ZP.*-comm (y * y) y))

  -- Coprime y (z³) gives Coprime y z.
  coprime-root : ∀ {y z} → Coprime y (CP.pow z 3) → Coprime y z
  coprime-root {y} {z} (s , t , e) = s , t * (z * z) , trans (cong (λ q → s * y + q) lem) e
    where
    lem : (t * (z * z)) * z ≡ t * CP.pow z 3
    lem = trans (ZP.*-assoc t (z * z) z) (trans (cong (t *_) (ZP.*-comm (z * z) z)) (cong (t *_) (sym (pow3 z))))

  cop-neg-right : ∀ {x y} → Coprime x y → Coprime x (- y)
  cop-neg-right {x} {y} (s , t , e) = s , - t , trans (cong (λ w → s * x + w) lem) e
    where
    lem : - t * - y ≡ t * y
    lem = trans (sym (ZP.neg-distribˡ-* t (- y))) (trans (cong -_ (sym (ZP.neg-distribʳ-* t y))) (ZP.neg-involutive (t * y)))

  -- x³ + y³ = z³ with x, y coprime: y and z are coprime.
  cop-yz : ∀ {x y z} → CP.pow x 3 + CP.pow y 3 ≡ CP.pow z 3 → Coprime x y → Coprime y z
  cop-yz {x} {y} {z} e cop =
    coprime-root {y} {z} (P.subst (Coprime y) e (coprime-add {y} {CP.pow x 3} (CP.coprime-pow {y} {x} 3 (CP.coprime-sym cop))))

  cop-xz : ∀ {x y z} → CP.pow x 3 + CP.pow y 3 ≡ CP.pow z 3 → Coprime x y → Coprime x z
  cop-xz {x} {y} {z} e cop = cop-yz {y} {x} {z} (trans (ZP.+-comm (CP.pow y 3) (CP.pow x 3)) e) (CP.coprime-sym cop)

------------------------------------------------------------------------
-- Cubes modulo 9, and one of x, y, z is divisible by 3

private
  -- r³ + s³ − t³ is not a multiple of 9 unless some residue is 0.
  Bad : Fin 3 → Fin 3 → Fin 3 → Set
  Bad r s t = (toℕ r ≡ 0) ⊎ (toℕ s ≡ 0) ⊎ (toℕ t ≡ 0) ⊎
    ¬ (+ 9 S.∣ (CP.pow (+ toℕ r) 3 + CP.pow (+ toℕ s) 3) ℤ.- CP.pow (+ toℕ t) 3)

  bad? : ∀ r s t → Dec (Bad r s t)
  bad? r s t = (toℕ r NP.≟ 0) ⊎? ((toℕ s NP.≟ 0) ⊎? ((toℕ t NP.≟ 0) ⊎?
    (¬? ((+ 9) ∣? ((CP.pow (+ toℕ r) 3 + CP.pow (+ toℕ s) 3) ℤ.- CP.pow (+ toℕ t) 3)))))

residue-check : ∀ r s t → Bad r s t
residue-check = from-yes (FP.all? λ r → FP.all? λ s → FP.all? λ t → bad? r s t)

private
  res : ℤ → Fin 3
  res x = fromℕ< (n%ℕd<d x 3)

  decomp : ∀ x → x ≡ + toℕ (res x) + (x ℤ./ℕ 3) * + 3
  decomp x = trans (a≡a%ℕn+[a/ℕn]*n x 3) (cong (λ r → + r + (x ℤ./ℕ 3) * + 3) (sym (FP.toℕ-fromℕ< (n%ℕd<d x 3))))

  -- (r + 3q)³ = r³ + 9·E(r,q)
  pow-residue : ∀ r q → CP.pow (r + q * + 3) 3 ≡ CP.pow r 3 + E r q * + 9
  pow-residue r q = trans (pow3 (r + q * + 3)) (trans (cube-mod9 r q) (cong (λ w → w + E r q * + 9) (sym (pow3 r))))

  -- x³ = r³ + 9·e for the residue r of x.
  pow3-res : ∀ x → Σ ℤ λ e → CP.pow x 3 ≡ CP.pow (+ toℕ (res x)) 3 + e * + 9
  pow3-res x = E (+ toℕ (res x)) (x ℤ./ℕ 3) , trans (cong (λ w → CP.pow w 3) (decomp x)) (pow-residue (+ toℕ (res x)) (x ℤ./ℕ 3))

  zero-div : ∀ x → toℕ (res x) ≡ 0 → Σ ℤ λ q → x ≡ q * + 3
  zero-div x h = (x ℤ./ℕ 3) , trans (decomp x) (trans (cong (λ r → + r + (x ℤ./ℕ 3) * + 3) h) (ZP.+-identityˡ _))

  -- (a + 9A) + (b + 9B) = c + 9C gives (a + b) − c = 9(C − (A + B)).
  combine : ∀ a b c A B C →
    (a + A * + 9) + (b + B * + 9) ≡ c + C * + 9 →
    (a + b) ℤ.- c ≡ (C + - (A + B)) * + 9
  combine a b c A B C e = begin
    (a + b) + - c ≡⟨ cong (λ w → w + - c) (sym (sub-r {a + b} {V} {c + C9} p)) ⟩
    ((c + C9) + - V) + - c ≡⟨ cong (λ w → w + - c) (ZP.+-assoc c C9 (- V)) ⟩
    (c + (C9 + - V)) + - c ≡⟨ cong (λ w → w + - c) (ZP.+-comm c (C9 + - V)) ⟩
    ((C9 + - V) + c) + - c ≡⟨ sub-r {C9 + - V} {c} refl ⟩
    C9 + - V ≡⟨ cong (λ w → C9 + w) (trans (cong -_ V≡) (ZP.neg-distribˡ-* (A + B) (+ 9))) ⟩
    C9 + (- (A + B)) * + 9 ≡⟨ sym (ZP.*-distribʳ-+ (+ 9) C (- (A + B))) ⟩
    (C + - (A + B)) * + 9 ∎
    where
    open P.≡-Reasoning
    C9 = C * + 9
    V = (A * + 9) + (B * + 9)
    p : (a + b) + V ≡ c + C9
    p = trans (sym (interchange a (A * + 9) b (B * + 9))) e
    -- V = (A + B) * 9
    V≡ : V ≡ (A + B) * + 9
    V≡ = sym (ZP.*-distribʳ-+ (+ 9) A B)

-- If x³ + y³ = z³ in ℤ, then 3 divides x, y or z.
three-divides-one : ∀ {x y z} → CP.pow x 3 + CP.pow y 3 ≡ CP.pow z 3 →
  (Σ ℤ λ q → x ≡ q * + 3) ⊎ (Σ ℤ λ q → y ≡ q * + 3) ⊎ (Σ ℤ λ q → z ≡ q * + 3)
three-divides-one {x} {y} {z} e = go (residue-check (res x) (res y) (res z))
  where
  go : Bad (res x) (res y) (res z) → (Σ ℤ λ q → x ≡ q * + 3) ⊎ (Σ ℤ λ q → y ≡ q * + 3) ⊎ (Σ ℤ λ q → z ≡ q * + 3)
  go (inj₁ h) = inj₁ (zero-div x h)
  go (inj₂ (inj₁ h)) = inj₂ (inj₁ (zero-div y h))
  go (inj₂ (inj₂ (inj₁ h))) = inj₂ (inj₂ (zero-div z h))
  go (inj₂ (inj₂ (inj₂ n9))) = ⊥-elim (n9 (S.divides (Cz + - (Cx + Cy)) (combine a b c Cx Cy Cz sum)))
    where
    a = CP.pow (+ toℕ (res x)) 3
    b = CP.pow (+ toℕ (res y)) 3
    c = CP.pow (+ toℕ (res z)) 3
    Cx = proj₁ (pow3-res x)
    Cy = proj₁ (pow3-res y)
    Cz = proj₁ (pow3-res z)
    sum : (a + Cx * + 9) + (b + Cy * + 9) ≡ c + Cz * + 9
    sum = trans (cong₂ _+_ (sym (proj₂ (pow3-res x))) (sym (proj₂ (pow3-res y)))) (trans e (proj₂ (pow3-res z)))

------------------------------------------------------------------------
-- The descent, as a parameter

module WithDescent
  (Coprime3-div3 : ∀ x y z → Coprime x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 →
     (Σ ℤ λ q → z ≡ q * + 3) → CP.pow x 3 + CP.pow y 3 ≢ CP.pow z 3)
  where

  -- Coprime solutions: 3 divides x, y or z (`three-divides-one`).
  coprime3 : ∀ x y z → Coprime x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → CP.pow x 3 + CP.pow y 3 ≢ CP.pow z 3
  coprime3 x y z cop x≢0 y≢0 z≢0 e = go (three-divides-one {x} {y} {z} e)
    where
    go : (Σ ℤ λ q → x ≡ q * + 3) ⊎ (Σ ℤ λ q → y ≡ q * + 3) ⊎ (Σ ℤ λ q → z ≡ q * + 3) → ⊥
    go (inj₁ dx) = Coprime3-div3 z (- y) x (cop-neg-right (CP.coprime-sym (cop-yz e cop))) z≢0 (neg-nz y≢0) x≢0 dx
      (trans (cong (λ w → CP.pow z 3 + w) (pow3-neg y)) (sub-r e))
    go (inj₂ (inj₁ dy)) = Coprime3-div3 z (- x) y (cop-neg-right (CP.coprime-sym (cop-xz e cop))) z≢0 (neg-nz x≢0) y≢0 dy
      (trans (cong (λ w → CP.pow z 3 + w) (pow3-neg x)) (sub-l e))
    go (inj₂ (inj₂ dz)) = Coprime3-div3 x y z cop x≢0 y≢0 z≢0 dz e

  private
    scale3 : ∀ g a b → CP.pow (g * a) 3 + CP.pow (g * b) 3 ≡ CP.pow g 3 * (CP.pow a 3 + CP.pow b 3)
    scale3 g a b = trans (cong₂ _+_ (CP.pow-* g a 3) (CP.pow-* g b 3)) (sym (ZP.*-distribˡ-+ (CP.pow g 3) (CP.pow a 3) (CP.pow b 3)))

    reduce : ∀ {x y z} → GCD x y → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → CP.pow x 3 + CP.pow y 3 ≡ CP.pow z 3 → ⊥
    reduce {x} {y} {z} G x≢0 y≢0 z≢0 e with GCD.g G ZP.≟ + 0
    ... | yes g0 = x≢0 (trans (GCD.a≈ G) (trans (cong (λ u → u * GCD.a₁ G) g0) (ZP.*-zeroˡ (GCD.a₁ G))))
    ... | no g≢0 = go (power-divides 2 {g} {z} {K} zz)
      where
      g = GCD.g G
      a = GCD.a₁ G
      b = GCD.b₁ G
      K = CP.pow a 3 + CP.pow b 3
      zz : CP.pow z 3 ≡ CP.pow g 3 * K
      zz = trans (sym e) (trans (cong₂ (λ u v → CP.pow u 3 + CP.pow v 3) (GCD.a≈ G) (GCD.b≈ G)) (scale3 g a b))
      a≢0 : a ≢ + 0
      a≢0 a0 = x≢0 (trans (GCD.a≈ G) (trans (cong (g *_) a0) (ZP.*-zeroʳ g)))
      b≢0 : b ≢ + 0
      b≢0 b0 = y≢0 (trans (GCD.b≈ G) (trans (cong (g *_) b0) (ZP.*-zeroʳ g)))
      go : (Σ ℤ λ w → z ≡ g * w) → ⊥
      go (w , hz) = coprime3 a b w (GCD.s G , GCD.t G , GCD.unit G) a≢0 b≢0 w≢0 (cancelZ (pow-nz 3 g≢0) (trans (sym zz) zw))
        where
        zw : CP.pow z 3 ≡ CP.pow g 3 * CP.pow w 3
        zw = trans (CP.pow-cong 3 hz) (CP.pow-* g w 3)
        w≢0 : w ≢ + 0
        w≢0 w0 = z≢0 (trans hz (trans (cong (g *_) w0) (ZP.*-zeroʳ g)))

  -- x³ + y³ ≠ z³ for nonzero integers.
  fermat-three : ∀ x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 → CP.pow x 3 + CP.pow y 3 ≢ CP.pow z 3
  fermat-three x y z x≢0 y≢0 z≢0 e = reduce {x} {y} {z} (gcdZ x y) x≢0 y≢0 z≢0 e

  -- x^(3(k+1)) + y^(3(k+1)) ≠ z^(3(k+1)) for nonzero integers.
  fermat-three-mul : ∀ k x y z → x ≢ + 0 → y ≢ + 0 → z ≢ + 0 →
    CP.pow x (3 ℕ.* suc k) + CP.pow y (3 ℕ.* suc k) ≢ CP.pow z (3 ℕ.* suc k)
  fermat-three-mul k x y z x≢0 y≢0 z≢0 e =
    fermat-three (CP.pow x m) (CP.pow y m) (CP.pow z m) (pow-nz m x≢0) (pow-nz m y≢0) (pow-nz m z≢0)
      (trans (cong₂ _+_ (sym (hp x)) (sym (hp y))) (trans e (hp z)))
    where
    m = suc k
    hp : ∀ x → CP.pow x (3 ℕ.* m) ≡ CP.pow (CP.pow x m) 3
    hp x = trans (cong (CP.pow x) (NP.*-comm 3 m)) (pow-mul x m 3)
