{-# OPTIONS --safe --without-K #-}
module NumberTheory.CubeAlgebra where

open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)
open P.≡-Reasoning

-- a + (b + c) = b + (a + c)
+-swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
+-swap a b c = trans (sym (ZP.+-assoc a b c)) (trans (cong (_+ c) (ZP.+-comm a b)) (ZP.+-assoc b a c))

-- (a + b) + (c + d) = (a + c) + (b + d)
interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange a b c d = begin
  (a + b) + (c + d) ≡⟨ ZP.+-assoc a b (c + d) ⟩
  a + (b + (c + d)) ≡⟨ cong (λ w → a + w) (+-swap b c d) ⟩
  a + (c + (b + d)) ≡⟨ sym (ZP.+-assoc a c (b + d)) ⟩
  (a + c) + (b + d) ∎

-- (a + (-X)) + (c + X) = a + c
cancel-mid : ∀ a c X → (a + - X) + (c + X) ≡ a + c
cancel-mid a c X = begin
  (a + - X) + (c + X) ≡⟨ ZP.+-assoc a (- X) (c + X) ⟩
  a + (- X + (c + X)) ≡⟨ cong (λ w → a + w) (cong (λ w → - X + w) (ZP.+-comm c X)) ⟩
  a + (- X + (X + c)) ≡⟨ cong (λ w → a + w) (sym (ZP.+-assoc (- X) X c)) ⟩
  a + ((- X + X) + c) ≡⟨ cong (λ w → a + w) (cong (_+ c) (ZP.+-inverseˡ X)) ⟩
  a + (+ 0 + c) ≡⟨ cong (λ w → a + w) (ZP.+-identityˡ c) ⟩
  a + c ∎

-- p³ in the form p * (p * p)
cube : ℤ → ℤ
cube p = p * (p * p)

-- (a + b)² = a² + ((ab + ab) + b²)
sq-add : ∀ a b → (a + b) * (a + b) ≡ a * a + ((a * b + a * b) + b * b)
sq-add a b = begin
  (a + b) * (a + b) ≡⟨ ZP.*-distribˡ-+ (a + b) a b ⟩
  (a + b) * a + (a + b) * b ≡⟨ cong₂ _+_ (ZP.*-distribʳ-+ a a b) (ZP.*-distribʳ-+ b a b) ⟩
  (a * a + b * a) + (a * b + b * b) ≡⟨ cong (λ w → (a * a + w) + (a * b + b * b)) (ZP.*-comm b a) ⟩
  (a * a + a * b) + (a * b + b * b) ≡⟨ ZP.+-assoc (a * a) (a * b) (a * b + b * b) ⟩
  a * a + (a * b + (a * b + b * b)) ≡⟨ cong (λ w → a * a + w) (sym (ZP.+-assoc (a * b) (a * b) (b * b))) ⟩
  a * a + ((a * b + a * b) + b * b) ∎

-- monomials
m1 : ∀ a b → b * (a * a) ≡ a * (a * b)
m1 a b = begin
  b * (a * a) ≡⟨ ZP.*-comm b (a * a) ⟩
  (a * a) * b ≡⟨ ZP.*-assoc a a b ⟩
  a * (a * b) ∎

m2 : ∀ a b → a * (b * b) ≡ b * (a * b)
m2 a b = begin
  a * (b * b) ≡⟨ sym (ZP.*-assoc a b b) ⟩
  (a * b) * b ≡⟨ ZP.*-comm (a * b) b ⟩
  b * (a * b) ∎

-- (a + b)³ = (a³ + b³) + ((X + (X + X)) + (Y + (Y + Y))),  X = a(ab), Y = b(ab)
cube-add : ∀ a b → cube (a + b) ≡
  (cube a + cube b) + ((a * (a * b) + (a * (a * b) + a * (a * b))) + (b * (a * b) + (b * (a * b) + b * (a * b))))
cube-add a b = begin
  (a + b) * ((a + b) * (a + b))
    ≡⟨ cong ((a + b) *_) (sq-add a b) ⟩
  (a + b) * (a * a + (P + b * b))
    ≡⟨ ZP.*-distribʳ-+ (a * a + (P + b * b)) a b ⟩
  a * (a * a + (P + b * b)) + b * (a * a + (P + b * b))
    ≡⟨ cong₂ _+_ (expand a) (expand b) ⟩
  (a * (a * a) + (a * P + a * (b * b))) + (b * (a * a) + (b * P + b * (b * b)))
    ≡⟨ interchange (a * (a * a)) (a * P + a * (b * b)) (b * (a * a)) (b * P + b * (b * b)) ⟩
  (a * (a * a) + b * (a * a)) + ((a * P + a * (b * b)) + (b * P + b * (b * b)))
    ≡⟨ cong₂ _+_ (cong (λ w → a * (a * a) + w) (m1 a b)) (interchange (a * P) (a * (b * b)) (b * P) (b * (b * b))) ⟩
  (cube a + X) + ((a * P + b * P) + (a * (b * b) + cube b))
    ≡⟨ cong (λ w → (cube a + X) + w) (cong₂ _+_ aP-bP (cong (_+ cube b) (m2 a b))) ⟩
  (cube a + X) + (((X + X) + (Y + Y)) + (Y + cube b))
    ≡⟨ final ⟩
  (cube a + cube b) + ((X + (X + X)) + (Y + (Y + Y))) ∎
  where
  P = a * b + a * b
  X = a * (a * b)
  Y = b * (a * b)
  expand : ∀ c → c * (a * a + (P + b * b)) ≡ c * (a * a) + (c * P + c * (b * b))
  expand c = trans (ZP.*-distribˡ-+ c (a * a) (P + b * b)) (cong (λ w → c * (a * a) + w) (ZP.*-distribˡ-+ c P (b * b)))
  aP-bP : a * P + b * P ≡ (X + X) + (Y + Y)
  aP-bP = cong₂ _+_ (ZP.*-distribˡ-+ a (a * b) (a * b)) (ZP.*-distribˡ-+ b (a * b) (a * b))
  final : (cube a + X) + (((X + X) + (Y + Y)) + (Y + cube b)) ≡ (cube a + cube b) + ((X + (X + X)) + (Y + (Y + Y)))
  final = begin
    (cube a + X) + (M + (Y + cube b)) ≡⟨ ZP.+-assoc (cube a) X (M + (Y + cube b)) ⟩
    cube a + (X + (M + (Y + cube b))) ≡⟨ cong (λ w → cube a + (X + (M + w))) (ZP.+-comm Y (cube b)) ⟩
    cube a + (X + (M + (cube b + Y))) ≡⟨ cong (λ w → cube a + (X + w)) (+-swap M (cube b) Y) ⟩
    cube a + (X + (cube b + (M + Y))) ≡⟨ cong (λ w → cube a + w) (+-swap X (cube b) (M + Y)) ⟩
    cube a + (cube b + (X + (M + Y))) ≡⟨ sym (ZP.+-assoc (cube a) (cube b) (X + (M + Y))) ⟩
    (cube a + cube b) + (X + (M + Y)) ≡⟨ cong (λ w → (cube a + cube b) + w) tail ⟩
    (cube a + cube b) + ((X + (X + X)) + (Y + (Y + Y))) ∎
    where
    M = (X + X) + (Y + Y)
    tail : X + (M + Y) ≡ (X + (X + X)) + (Y + (Y + Y))
    tail = begin
      X + (((X + X) + (Y + Y)) + Y) ≡⟨ cong (λ w → X + w) (ZP.+-assoc (X + X) (Y + Y) Y) ⟩
      X + ((X + X) + ((Y + Y) + Y)) ≡⟨ sym (ZP.+-assoc X (X + X) ((Y + Y) + Y)) ⟩
      (X + (X + X)) + ((Y + Y) + Y) ≡⟨ cong (λ w → (X + (X + X)) + w) (ZP.+-assoc Y Y Y) ⟩
      (X + (X + X)) + (Y + (Y + Y)) ∎

------------------------------------------------------------------------
-- Cubes modulo 9: (r + 3q)³ = r³ + 9·E(r,q)

pullʳ : ∀ c d k → c * (d * k) ≡ (c * d) * k
pullʳ c d k = sym (ZP.*-assoc c d k)

pullˡ : ∀ c k d → (c * k) * d ≡ (c * d) * k
pullˡ c k d = trans (ZP.*-assoc c k d) (trans (cong (λ w → c * w) (ZP.*-comm k d)) (pullʳ c d k))

-- n + (n + n) = 3n
triple : ∀ n → n + (n + n) ≡ n * + 3
triple n = begin
  n + (n + n) ≡⟨ cong₂ _+_ (sym (ZP.*-identityʳ n)) (cong₂ _+_ (sym (ZP.*-identityʳ n)) (sym (ZP.*-identityʳ n))) ⟩
  n * + 1 + (n * + 1 + n * + 1) ≡⟨ cong (λ w → n * + 1 + w) (sym (ZP.*-distribˡ-+ n (+ 1) (+ 1))) ⟩
  n * + 1 + n * + 2 ≡⟨ sym (ZP.*-distribˡ-+ n (+ 1) (+ 2)) ⟩
  n * + 3 ∎

-- (n * 3) * 3 = n * 9 and (n * 9) * 3 = (n * 3) * 9
x3x3 : ∀ n → (n * + 3) * + 3 ≡ n * + 9
x3x3 n = ZP.*-assoc n (+ 3) (+ 3)

x9x3 : ∀ n → (n * + 9) * + 3 ≡ (n * + 3) * + 9
x9x3 n = trans (ZP.*-assoc n (+ 9) (+ 3)) (sym (ZP.*-assoc n (+ 3) (+ 9)))

-- the cofactor
E : ℤ → ℤ → ℤ
E r q = r * (r * q) + ((q * (r * q)) * + 3 + (q * (q * q)) * + 3)

cube-mod9 : ∀ r q → cube (r + q * + 3) ≡ cube r + E r q * + 9
cube-mod9 r q = begin
  cube (r + b) ≡⟨ cube-add r b ⟩
  (cube r + cube b) + ((X + (X + X)) + (Y + (Y + Y))) ≡⟨ cong₂ _+_ (cong (λ w → cube r + w) cb) (cong₂ _+_ (triple X) (triple Y)) ⟩
  (cube r + (q * (q * q)) * + 3 * + 9) + ((X * + 3) + (Y * + 3)) ≡⟨ cong (λ w → (cube r + C9) + w) (cong₂ _+_ x3 y3) ⟩
  (cube r + C9) + (A9 + B9) ≡⟨ ZP.+-assoc (cube r) C9 (A9 + B9) ⟩
  cube r + (C9 + (A9 + B9)) ≡⟨ cong (λ w → cube r + w) (+-swap C9 A9 B9) ⟩
  cube r + (A9 + (C9 + B9)) ≡⟨ cong (λ w → cube r + (A9 + w)) (ZP.+-comm C9 B9) ⟩
  cube r + (A9 + (B9 + C9)) ≡⟨ cong (λ w → cube r + w) (sym (trans (ZP.*-distribʳ-+ (+ 9) (r * (r * q)) _) (cong (λ w → r * (r * q) * + 9 + w) (ZP.*-distribʳ-+ (+ 9) ((q * (r * q)) * + 3) ((q * (q * q)) * + 3))))) ⟩
  cube r + E r q * + 9 ∎
  where
  b = q * + 3
  X = r * (r * b)
  Y = b * (r * b)
  C9 = ((q * (q * q)) * + 3) * + 9
  A9 = (r * (r * q)) * + 9
  B9 = ((q * (r * q)) * + 3) * + 9
  cb : cube b ≡ C9
  cb = begin
    (q * + 3) * ((q * + 3) * (q * + 3)) ≡⟨ cong (λ w → (q * + 3) * w) (trans (pullˡ q (+ 3) (q * + 3)) (cong (λ w → w * + 3) (pullʳ q q (+ 3)))) ⟩
    (q * + 3) * (((q * q) * + 3) * + 3) ≡⟨ cong (λ w → (q * + 3) * w) (x3x3 (q * q)) ⟩
    (q * + 3) * ((q * q) * + 9) ≡⟨ pullˡ q (+ 3) ((q * q) * + 9) ⟩
    (q * ((q * q) * + 9)) * + 3 ≡⟨ cong (λ w → w * + 3) (pullʳ q (q * q) (+ 9)) ⟩
    ((q * (q * q)) * + 9) * + 3 ≡⟨ x9x3 (q * (q * q)) ⟩
    C9 ∎
  x3 : X * + 3 ≡ A9
  x3 = trans (cong (λ w → w * + 3) (trans (cong (λ w → r * w) (pullʳ r q (+ 3))) (pullʳ r (r * q) (+ 3)))) (x3x3 (r * (r * q)))
  y3 : Y * + 3 ≡ B9
  y3 = trans (cong (λ w → w * + 3) (trans (cong (λ w → (q * + 3) * w) (pullʳ r q (+ 3))) (trans (pullˡ q (+ 3) ((r * q) * + 3)) (cong (λ w → w * + 3) (pullʳ q (r * q) (+ 3)))))) (x3x3 ((q * (r * q)) * + 3))
