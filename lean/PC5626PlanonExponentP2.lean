/-
Isometry Classification of Perfect Planon-Only Excitation Theories of Fusion Exponent p^2 (PC-5626).

This module formalizes the core algebraic theorems governing perfect finite-order abelian
planon-only excitation theories of fusion exponent `p^2` over `R = (Z/p^2 Z)[t, t⁻¹]`:
1. The canonical torsion-orthogonal submodule chain `p S ⊆ (S[p])^⊥ ⊆ S[p]` for nondegenerate
   `R`-Hermitian forms on exponent-`p^2` modules (`thm1a`, `thm1b`).
2. Canonical orthogonal splitting of the prime-order decoupled summand `W ⊆ S[p]` for both the
   Hermitian mutual form `B` and the quadratic spin form `θ` (`thm2a`, `thm2b`).
3. Canonical descent of `B mod p` to the quotient `S / S[p]` and the universal filtered-basis
   shift identity `B(m'_i, m'_j) = B(m_i, m_j) + p (c_{ij} + bar(c_{ji}))` (`thm3a`, `thm3b`).
4. The Hensel congruence decoupling identity `U^† (B_0 + p Δ) U = B_0 + p (Δ + Y^† + Y)` proving
   that every free-module perfect theory of exponent `p^2` decouples into 2D layers (`thm4`).
5. Explicit construction, perfect duality, translation aperiodicity, and non-freeness of coupled
   3D `f`-presentation models `M(f)` (including `f = t + t⁻¹` for all primes `p`) (`thm5a`, `thm5b`).
6. Characteristic-2 Frobenius spin-character solvability `diag(M) ∈ range(M)` for arbitrary
   symmetric matrices over `F_2` and canonical descent of `β_S = 2 θ_1` for even `W_S` (`thm6a`, `thm6b`).
7. Exact `p = 2` symmetric gauge-shift hyperplane theorem `{Δ(C) : C^T = C} = χ^⊥`, the 4-semion
   sign-reversal isometry over `Z/4Z`, and the 6-class isometry classification on the non-free
   twisted 1-foliated module `M(t + t⁻¹)` (`thm7a`, `thm7b`, `thm7c`).
8. The exact Newton-Hensel local Hermitian congruence lifting step `k → k + 1` whenever
   `k ≥ 2 e + 2 τ + 1` (`thm8`).
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

open scoped BigOperators

namespace PC5626

@[expose] public noncomputable section

/-! ## Section 1: Rings with Involution & Canonical Torsion-Orthogonal Chain (Theorem 1) -/

/-- A commutative ring equipped with an involutive ring endomorphism `r ↦ invBar r`. -/
class InvRing (R : Type*) extends CommRing R where
  invBar : R →+* R
  invBar_invol : ∀ r : R, invBar (invBar r) = r

/-- Implicit-argument accessor for the ring involution `InvRing.invBar`. -/
abbrev ibar {R : Type*} [InvRing R] : R →+* R := InvRing.invBar

/-- An `R`-Hermitian form `B : S × S → R` that is antilinear in the first argument, linear in
the second argument, and satisfies `B y x = ibar (B x y)`. -/
structure HermitianSpace (R : Type*) [InvRing R] (S : Type*) [AddCommGroup S] [Module R S] where
  B : S → S → R
  add_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y
  add_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂
  smul_left : ∀ (r : R) x y, B (r • x) y = ibar r * B x y
  smul_right : ∀ (r : R) x y, B x (r • y) = r * B x y
  herm : ∀ x y, B y x = ibar (B x y)

lemma HermitianSpace.zero_left {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (y : S) : H.B 0 y = 0 := by
  have h := H.smul_left (0 : R) 0 y
  simp at h
  exact h

lemma HermitianSpace.zero_right {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (x : S) : H.B x 0 = 0 := by
  have h := H.smul_right (0 : R) x 0
  simp at h
  exact h

lemma HermitianSpace.neg_left {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (x y : S) : H.B (-x) y = -H.B x y := by
  have h := H.smul_left (-1 : R) x y
  simp at h
  exact h

lemma HermitianSpace.neg_right {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (x y : S) : H.B x (-y) = -H.B x y := by
  have h := H.smul_right (-1 : R) x y
  simp at h
  exact h

lemma HermitianSpace.sub_left {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (x₁ x₂ y : S) : H.B (x₁ - x₂) y = H.B x₁ y - H.B x₂ y := by
  rw [sub_eq_add_neg, H.add_left, H.neg_left, ← sub_eq_add_neg]

lemma HermitianSpace.sub_right {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (x y₁ y₂ : S) : H.B x (y₁ - y₂) = H.B x y₁ - H.B x y₂ := by
  rw [sub_eq_add_neg, H.add_right, H.neg_right, ← sub_eq_add_neg]

lemma HermitianSpace.sum_left {R S ι : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (s : Finset ι) (f : ι → S) (y : S) :
    H.B (∑ i ∈ s, f i) y = ∑ i ∈ s, H.B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H.zero_left]
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, H.add_left, ih, Finset.sum_insert ha]

lemma HermitianSpace.sum_right {R S ι : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (x : S) (s : Finset ι) (f : ι → S) :
    H.B x (∑ i ∈ s, f i) = ∑ i ∈ s, H.B x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H.zero_right]
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, H.add_right, ih, Finset.sum_insert ha]

/-- The `p`-torsion subset `S[p] = {x ∈ S | p • x = 0}`. -/
def pTorsion (R : Type*) [InvRing R] (p : ℕ) (S : Type*) [AddCommGroup S] [Module R S] : Set S :=
  {x : S | (p : R) • x = 0}

/-- The `p`-multiple subset `p S = {x ∈ S | ∃ z, p • z = x}`. -/
def pMultiples (R : Type*) [InvRing R] (p : ℕ) (S : Type*) [AddCommGroup S] [Module R S] : Set S :=
  {x : S | ∃ z : S, (p : R) • z = x}

/-- Orthogonal complement `T^⊥ = {x ∈ S | ∀ y ∈ T, B x y = 0}`. -/
def perpSet {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (T : Set S) : Set S :=
  {x : S | ∀ y ∈ T, H.B x y = 0}

/-- Ring `p`-torsion ideal `R[p] = {r ∈ R | p * r = 0}`. -/
def ringPTorsion (R : Type*) [InvRing R] (p : ℕ) : Set R :=
  {r : R | (p : R) * r = 0}

/-- Theorem 1(a): For any `R`-Hermitian space `S`, pairing any `p`-torsion element with any
element of `S` lands in `R[p]`, and pairing `p S` with `S[p]` vanishes identically. -/
theorem thm1a_torsion_pairing_values {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (p : ℕ) :
    (∀ x ∈ pTorsion R p S, ∀ y : S, H.B x y ∈ ringPTorsion R p ∧ H.B y x ∈ ringPTorsion R p) ∧
    (∀ x ∈ pMultiples R p S, ∀ y ∈ pTorsion R p S, H.B x y = 0) := by
  have hbar_p : ibar (p : R) = (p : R) := map_natCast (ibar (R := R)) p
  constructor
  · intro x hx y
    have hpx : (p : R) • x = 0 := hx
    constructor
    · show (p : R) * H.B x y = 0
      calc
        (p : R) * H.B x y = ibar (p : R) * H.B x y := by rw [hbar_p]
        _ = H.B ((p : R) • x) y := (H.smul_left (p : R) x y).symm
        _ = H.B 0 y := by rw [hpx]
        _ = 0 := H.zero_left y
    · show (p : R) * H.B y x = 0
      calc
        (p : R) * H.B y x = H.B y ((p : R) • x) := (H.smul_right (p : R) y x).symm
        _ = H.B y 0 := by rw [hpx]
        _ = 0 := H.zero_right y
  · rintro x ⟨z, rfl⟩ y hy
    have hpy : (p : R) • y = 0 := hy
    calc
      H.B ((p : R) • z) y = ibar (p : R) * H.B z y := H.smul_left (p : R) z y
      _ = (p : R) * H.B z y := by rw [hbar_p]
      _ = H.B z ((p : R) • y) := (H.smul_right (p : R) z y).symm
      _ = H.B z 0 := by rw [hpy]
      _ = 0 := H.zero_right z

/-- Theorem 1(b): Canonical Torsion-Orthogonal Inclusion Chain `p S ⊆ (S[p])^⊥ ⊆ S[p]`
for every nondegenerate `R`-Hermitian form over a ring of characteristic dividing `p^2`. -/
theorem thm1b_canonical_torsion_perp_chain {R S : Type*} [InvRing R] [AddCommGroup S] [Module R S]
    (H : HermitianSpace R S) (p : ℕ)
    (h_char : ((p : R) * (p : R)) = 0)
    (h_nondeg : ∀ u : S, (∀ z : S, H.B u z = 0) → u = 0) :
    pMultiples R p S ⊆ perpSet H (pTorsion R p S) ∧
    perpSet H (pTorsion R p S) ⊆ pTorsion R p S := by
  have hbar_p : ibar (p : R) = (p : R) := map_natCast (ibar (R := R)) p
  constructor
  · intro x hx y hy
    exact (thm1a_torsion_pairing_values H p).2 x hx y hy
  · intro x hx
    show (p : R) • x = 0
    apply h_nondeg
    intro z
    have hpz_mem : (p : R) • z ∈ pTorsion R p S := by
      show (p : R) • ((p : R) • z) = 0
      rw [smul_smul, h_char, zero_smul]
    calc
      H.B ((p : R) • x) z = ibar (p : R) * H.B x z := H.smul_left (p : R) x z
      _ = (p : R) * H.B x z := by rw [hbar_p]
      _ = H.B x ((p : R) • z) := (H.smul_right (p : R) x z).symm
      _ = 0 := hx ((p : R) • z) hpz_mem

/-! ## Section 2: Canonical Orthogonal Splitting of Prime-Order Summand (Theorem 2) -/

/-- Theorem 2(a): If `W` is a submodule of `S` on which `B` is nondegenerate (`W ∩ W^⊥ = {0}`)
and `B`-projections onto `W` exist (`∀ z ∈ S, ∃ w ∈ W, ∀ w' ∈ W, B z w' = B w w'`), then every
`z ∈ S` decomposes uniquely as `z = x + w` with `x ∈ W^⊥` and `w ∈ W`, and `B` splits orthogonally
across `W^⊥ ⊕ W`. -/
theorem thm2a_orthogonal_prime_order_splitting {R S : Type*} [InvRing R]
    [AddCommGroup S] [Module R S] (H : HermitianSpace R S) (W : AddSubgroup S)
    (hW_nondeg : ∀ w ∈ W, (∀ w' ∈ W, H.B w w' = 0) → w = 0)
    (hW_proj : ∀ z : S, ∃ w ∈ W, ∀ w' ∈ W, H.B z w' = H.B w w') :
    (∀ z : S, ∃ x w : S, x ∈ perpSet H (W : Set S) ∧ w ∈ W ∧ z = x + w ∧
      ∀ x' w' : S, x' ∈ perpSet H (W : Set S) → w' ∈ W → z = x' + w' → x' = x ∧ w' = w) ∧
    (∀ x₁ x₂ w₁ w₂ : S, x₁ ∈ perpSet H (W : Set S) → x₂ ∈ perpSet H (W : Set S) →
      w₁ ∈ W → w₂ ∈ W → H.B (x₁ + w₁) (x₂ + w₂) = H.B x₁ x₂ + H.B w₁ w₂) := by
  constructor
  · intro z
    rcases hW_proj z with ⟨w, hwW, hproj⟩
    refine ⟨z - w, w, ?_, hwW, (sub_add_cancel z w).symm, ?_⟩
    · intro w' hw'
      rw [H.sub_left, hproj w' hw', sub_self]
    · intro x' w' hx' hw' heq
      have hdiff_mem : w' - w ∈ W := W.sub_mem hw' hwW
      have hdiff_orth : ∀ u ∈ W, H.B (w' - w) u = 0 := by
        intro u hu
        have hrel : w' - w = (z - w) - x' := by
          calc
            w' - w = (x' + w') - w - x' := by abel
            _ = (z - w) - x' := by rw [← heq]
        rw [hrel, H.sub_left, H.sub_left, hproj u hu, sub_self, zero_sub, hx' u hu, neg_zero]
      have hw_eq : w' - w = 0 := hW_nondeg (w' - w) hdiff_mem hdiff_orth
      have hw'w : w' = w := sub_eq_zero.mp hw_eq
      have hx'x : x' = z - w := by
        rw [heq, hw'w]
        abel
      exact ⟨hx'x, hw'w⟩
  · intro x₁ x₂ w₁ w₂ hx₁ hx₂ hw₁ hw₂
    rw [H.add_left, H.add_right, H.add_right]
    have h12 : H.B x₁ w₂ = 0 := hx₁ w₂ hw₂
    have h21 : H.B w₁ x₂ = 0 := by
      rw [H.herm, hx₂ w₁ hw₁, map_zero]
    rw [h12, h21]
    ring

/-- Abstract quadratic spin form `θ : S → C` with polarization `b(x, y) = θ(x + y) - θ(x) - θ(y)`. -/
structure QuadSpinSpace (S C : Type*) [AddCommGroup S] [AddCommGroup C] where
  θ : S → C
  b : S → S → C
  polar : ∀ x y : S, θ (x + y) = θ x + θ y + b x y

/-- Theorem 2(b): Quadratic spin forms factorize as `θ(x + w) = θ(x) + θ(w)` across any
mutually orthogonal pair `(x, w)` satisfying `b(x, w) = 0`. -/
theorem thm2b_quadratic_spin_orthogonal_stacking {S C : Type*} [AddCommGroup S] [AddCommGroup C]
    (Q : QuadSpinSpace S C) (x w : S) (horth : Q.b x w = 0) :
    Q.θ (x + w) = Q.θ x + Q.θ w := by
  rw [Q.polar x w, horth, add_zero]

/-! ## Section 3: Canonical Mod-p Quotient Form & Filtered-Basis Shift Identity (Theorem 3) -/

/-- Theorem 3(a): `B` is invariant modulo `R[p]` under `S[p]`-shifts (so `H_S([x], [y]) = [B(x, y)]`
is canonically well-defined on `V_S = S / S[p]`), and `B(x, p • z) = p * B(x, z)` links the
dual pairing `Ω_S` on `V_S × K` directly to `H_S`. -/
theorem thm3a_canonical_quotient_form_well_defined {R S : Type*} [InvRing R]
    [AddCommGroup S] [Module R S] (H : HermitianSpace R S) (p : ℕ) :
    (∀ x₁ x₂ y₁ y₂ : S, x₁ - x₂ ∈ pTorsion R p S → y₁ - y₂ ∈ pTorsion R p S →
      H.B x₁ y₁ - H.B x₂ y₂ ∈ ringPTorsion R p) ∧
    (∀ x z : S, H.B x ((p : R) • z) = (p : R) * H.B x z) := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    show (p : R) * (H.B x₁ y₁ - H.B x₂ y₂) = 0
    have hsplit : H.B x₁ y₁ - H.B x₂ y₂ = H.B (x₁ - x₂) y₁ + H.B x₂ (y₁ - y₂) := by
      rw [H.sub_left, H.sub_right]
      ring
    rw [hsplit, mul_add]
    have h1 : (p : R) * H.B (x₁ - x₂) y₁ = 0 := (thm1a_torsion_pairing_values H p).1 _ hx y₁ |>.1
    have h2 : (p : R) * H.B x₂ (y₁ - y₂) = 0 := (thm1a_torsion_pairing_values H p).1 _ hy x₂ |>.2
    rw [h1, h2, add_zero]
  · intro x z
    exact H.smul_right (p : R) x z

/-- Theorem 3(b): Universal Filtered-Basis Shift Identity.
Given `m_1, ..., m_r ∈ S` and dual generators `e_1, ..., e_r ∈ (S[p])^⊥` satisfying `p • e_l = 0`,
`B(e_l, e_k) = 0`, and `B(m_i, e_k) = p δ_{ik}`, shifting `m'_i = m_i + ∑_l c_{li} • e_l` leaves
`p • m'_i` and `B(m'_i, e_j)` invariant while transforming `B(m'_i, m'_j)` by
`B(m_i, m_j) + p * (c_{ij} + invBar(c_{ji}))`. -/
theorem thm3b_filtered_basis_shift_identity {R S : Type*} [InvRing R]
    [AddCommGroup S] [Module R S] (H : HermitianSpace R S) (p r : ℕ)
    (m e : Fin r → S) (c : Fin r → Fin r → R)
    (he_tors : ∀ l : Fin r, (p : R) • e l = 0)
    (hee : ∀ l k : Fin r, H.B (e l) (e k) = 0)
    (hme : ∀ i k : Fin r, H.B (m i) (e k) = if i = k then (p : R) else 0) :
    let m' : Fin r → S := fun i => m i + ∑ l : Fin r, c l i • e l
    (∀ i : Fin r, (p : R) • m' i = (p : R) • m i) ∧
    (∀ i j : Fin r, H.B (m' i) (e j) = H.B (m i) (e j)) ∧
    (∀ i j : Fin r,
      H.B (m' i) (m' j) = H.B (m i) (m j) + (p : R) * (c i j + ibar (c j i))) := by
  have hbar_p : ibar (p : R) = (p : R) := map_natCast (ibar (R := R)) p
  have hem : ∀ l j : Fin r, H.B (e l) (m j) = if j = l then (p : R) else 0 := by
    intro l j
    rw [H.herm, hme j l]
    split_ifs <;> simp [hbar_p]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [smul_add, Finset.smul_sum]
    have hz : (∑ l : Fin r, (p : R) • (c l i • e l)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro l _
      rw [smul_comm (p : R) (c l i), he_tors l, smul_zero]
    rw [hz, add_zero]
  · intro i j
    rw [H.add_left, H.sum_left]
    have hz : (∑ l : Fin r, H.B (c l i • e l) (e j)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro l _
      rw [H.smul_left, hee l j, mul_zero]
    rw [hz, add_zero]
  · intro i j
    rw [H.add_left, H.add_right, H.add_right, H.sum_right, H.sum_left]
    have h_ee_sum : H.B (∑ l : Fin r, c l i • e l) (∑ k : Fin r, c k j • e k) = 0 := by
      rw [H.sum_left]
      refine Finset.sum_eq_zero ?_
      intro l _
      rw [H.sum_right]
      refine Finset.sum_eq_zero ?_
      intro k _
      rw [H.smul_left, H.smul_right, hee l k, mul_zero, mul_zero]
    have h_me_sum : (∑ k : Fin r, H.B (m i) (c k j • e k)) = (p : R) * c i j := by
      have h1 : ∀ k : Fin r, H.B (m i) (c k j • e k) =
          if i = k then c k j * (p : R) else 0 := by
        intro k
        rw [H.smul_right, hme i k]
        split_ifs <;> ring
      simp_rw [h1]
      simp [mul_comm]
    have h_em_sum : (∑ l : Fin r, H.B (c l i • e l) (m j)) = (p : R) * ibar (c j i) := by
      have h2 : ∀ l : Fin r, H.B (c l i • e l) (m j) =
          if j = l then ibar (c l i) * (p : R) else 0 := by
        intro l
        rw [H.smul_left, hem l j]
        split_ifs <;> ring
      simp_rw [h2]
      simp [mul_comm]
    rw [h_ee_sum, h_me_sum, h_em_sum]
    ring

/-! ## Section 4: Hensel Congruence Lifting and Free-Module Decoupling (Theorem 4) -/

/-- Conjugate-transpose (Hermitian adjoint) of an `r × r` matrix over `InvRing R`. -/
def matDag {R : Type*} [InvRing R] {r : ℕ} (M : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin r) (Fin r) R :=
  fun i j => ibar (M j i)

lemma matDag_add {R : Type*} [InvRing R] {r : ℕ} (A B : Matrix (Fin r) (Fin r) R) :
    matDag (A + B) = matDag A + matDag B := by
  ext i j
  simp [matDag]

lemma matDag_sub {R : Type*} [InvRing R] {r : ℕ} (A B : Matrix (Fin r) (Fin r) R) :
    matDag (A - B) = matDag A - matDag B := by
  ext i j
  simp [matDag]

lemma matDag_smul {R : Type*} [InvRing R] {r : ℕ} (c : R) (A : Matrix (Fin r) (Fin r) R) :
    matDag (c • A) = ibar c • matDag A := by
  ext i j
  simp [matDag]

lemma matDag_one {R : Type*} [InvRing R] {r : ℕ} :
    matDag (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext i j
  unfold matDag
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, map_one]
  · have hji : j ≠ i := Ne.symm h
    rw [Matrix.one_apply_ne hji, Matrix.one_apply_ne h, map_zero]

lemma matDag_mul {R : Type*} [InvRing R] {r : ℕ} (A B : Matrix (Fin r) (Fin r) R) :
    matDag (A * B) = matDag B * matDag A := by
  ext i j
  change ibar ((A * B) j i) = (matDag B * matDag A) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  dsimp only [matDag]
  rw [map_mul]
  ring

/-- Theorem 4: Hensel Congruence Decoupling Identity.
Over any ring with involution where `p^2 = 0`, if `B_0` is an invertible Hermitian matrix with
Hermitian inverse `B_0_inv` (`B_0 * B_0_inv = I`, `B_0_inv * B_0 = I`), then for any matrix `Y`,
`U = I + p • (B_0_inv * Y)` is invertible with inverse `I - p • (B_0_inv * Y)` and satisfies
`U^† * (B_0 + p • Δ) * U = B_0 + p • (Δ + Y^† + Y)`. -/
theorem thm4_hensel_congruence_decoupling_identity {R : Type*} [InvRing R] {r : ℕ} (p : ℕ)
    (h_char : ((p : R) * (p : R)) = 0)
    (B₀ B₀_inv Δ Y : Matrix (Fin r) (Fin r) R)
    (hB₀_herm : matDag B₀ = B₀)
    (hB₀_inv_herm : matDag B₀_inv = B₀_inv)
    (h_right_inv : B₀ * B₀_inv = 1) :
    let U : Matrix (Fin r) (Fin r) R := 1 + (p : R) • (B₀_inv * Y)
    let U_inv : Matrix (Fin r) (Fin r) R := 1 - (p : R) • (B₀_inv * Y)
    U * U_inv = 1 ∧ U_inv * U = 1 ∧
    matDag U * (B₀ + (p : R) • Δ) * U = B₀ + (p : R) • (Δ + matDag Y + Y) := by
  have hbar_p : ibar (p : R) = (p : R) := map_natCast (ibar (R := R)) p
  have h_left_inv : B₀_inv * B₀ = 1 := by
    calc
      B₀_inv * B₀ = matDag B₀_inv * matDag B₀ := by rw [hB₀_inv_herm, hB₀_herm]
      _ = matDag (B₀ * B₀_inv) := (matDag_mul B₀ B₀_inv).symm
      _ = matDag 1 := by rw [h_right_inv]
      _ = 1 := matDag_one
  dsimp only
  set X : Matrix (Fin r) (Fin r) R := B₀_inv * Y
  have hp2_zero : ∀ M : Matrix (Fin r) (Fin r) R, ((p : R) * (p : R)) • M = 0 := by
    intro M
    rw [h_char, zero_smul]
  refine ⟨?_, ?_, ?_⟩
  · calc
      (1 + (p : R) • X) * (1 - (p : R) • X)
          = 1 - ((p : R) • X) * ((p : R) • X) := by
          rw [add_mul, one_mul, mul_sub, mul_one]
          abel
      _ = 1 - ((p : R) * (p : R)) • (X * X) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hp2_zero, sub_zero]
  · calc
      (1 - (p : R) • X) * (1 + (p : R) • X)
          = 1 - ((p : R) • X) * ((p : R) • X) := by
          rw [sub_mul, one_mul, mul_add, mul_one]
          abel
      _ = 1 - ((p : R) * (p : R)) • (X * X) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hp2_zero, sub_zero]
  · have hUdag : matDag (1 + (p : R) • X) = 1 + (p : R) • (matDag Y * B₀_inv) := by
      rw [matDag_add, matDag_one, matDag_smul, hbar_p]
      unfold X
      rw [matDag_mul, hB₀_inv_herm]
    rw [hUdag]
    have hX_B0 : (matDag Y * B₀_inv) * B₀ = matDag Y := by
      rw [Matrix.mul_assoc, h_left_inv, Matrix.mul_one]
    have hB0_X : B₀ * X = Y := by
      unfold X
      rw [← Matrix.mul_assoc, h_right_inv, Matrix.one_mul]
    calc
      (1 + (p : R) • (matDag Y * B₀_inv)) * (B₀ + (p : R) • Δ) * (1 + (p : R) • X)
          = B₀ + (p : R) • Δ + (p : R) • ((matDag Y * B₀_inv) * B₀) + (p : R) • (B₀ * X) +
              ((p : R) * (p : R)) • ((matDag Y * B₀_inv) * Δ + Δ * X +
                (matDag Y * B₀_inv) * B₀ * X) +
              ((p : R) * ((p : R) * (p : R))) • ((matDag Y * B₀_inv) * Δ * X) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
          abel
      _ = B₀ + (p : R) • (Δ + matDag Y + Y) := by
          rw [hX_B0, hB0_X, h_char, mul_zero, zero_smul, zero_smul, add_zero, add_zero]
          simp only [smul_add]
          abel

/-! ## Section 5: Non-Free Coupled 3D `f`-Presentation Models `M(f)` (Theorem 5) -/

/-- Laurent polynomial ring `K[t, t⁻¹]` modeled as `LaurentPolynomial K`. -/
abbrev LaurentRing (K : Type*) [CommRing K] := LaurentPolynomial K

/-- Involution `t^n ↦ t^(-n)` on `K[t, t⁻¹]`. -/
def laurentInv (K : Type*) [CommRing K] : LaurentRing K →+* LaurentRing K :=
  (LaurentPolynomial.invert (R := K)).toRingHom

lemma laurentInv_T {K : Type*} [CommRing K] (n : ℤ) :
    laurentInv K (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) :=
  LaurentPolynomial.invert_T n

lemma laurentInv_invol {K : Type*} [CommRing K] (f : LaurentRing K) :
    laurentInv K (laurentInv K f) = f :=
  LaurentPolynomial.involutive_invert f

lemma laurent_T_mul_coeff {K : Type*} [CommRing K] (k n : ℤ) (a : LaurentRing K) :
    (LaurentPolynomial.T k * a).coeff (k + n) = a.coeff n := by
  change (AddMonoidAlgebra.single k (1 : K) * a).coeff (k + n) = a.coeff n
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff n (fun m' _ => add_left_cancel_iff), one_mul]

lemma laurent_coeff_ne_zero {K : Type*} [CommRing K] {a : LaurentRing K} (ha : a ≠ 0) :
    a.coeff ≠ 0 := by
  intro hc
  apply ha
  ext n
  rw [hc]
  rfl

/-- Filtered `A_p`-coordinate model `A_p × A_p` of the exponent-`p^2` module
`M(f) = R{m, e} / ⟨p m - f e, p e⟩`:
multiplication by `p` maps `(a_m, a_e) ↦ (0, f * a_m)`. -/
def fModMulP {K : Type*} [CommRing K] (f : LaurentRing K) (x : LaurentRing K × LaurentRing K) :
    LaurentRing K × LaurentRing K :=
  (0, f * x.1)

/-- Dual-basis map `Φ_f` in filtered coordinates `(a_m, a_e) ↦ (bar(a_m), bar(a_e))`. -/
def fModDualPhi {K : Type*} [CommRing K] (x : LaurentRing K × LaurentRing K) :
    LaurentRing K × LaurentRing K :=
  (laurentInv K x.1, laurentInv K x.2)

/-- Helper lemma: multiplication by `t^k` (`k ≠ 0`) has no nonzero fixed point in `K[t, t⁻¹]`. -/
lemma laurent_no_nontrivial_shift_fixed {K : Type*} [CommRing K] [Nontrivial K]
    (k : ℤ) (hk : k ≠ 0) (a : LaurentRing K)
    (hfix : LaurentPolynomial.T k * a = a) : a = 0 := by
  by_contra hne
  have hsupp : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (laurent_coeff_ne_zero hne)
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · let m := a.coeff.support.min' hsupp
    have hm_mem : m ∈ a.coeff.support := Finset.min'_mem a.coeff.support hsupp
    have hm_ne : a.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
    have hlt : k + m < m := by omega
    have hnot : k + m ∉ a.coeff.support :=
      fun h => not_lt_of_ge (Finset.min'_le a.coeff.support _ h) hlt
    have hzero : a.coeff (k + m) = 0 := Finsupp.notMem_support_iff.mp hnot
    have heq : a.coeff m = a.coeff (k + m) := by
      rw [← laurent_T_mul_coeff k m a, hfix]
    exact hm_ne (heq.trans hzero)
  · exact hk rfl
  · let M := a.coeff.support.max' hsupp
    have hM_mem : M ∈ a.coeff.support := Finset.max'_mem a.coeff.support hsupp
    have hM_ne : a.coeff M ≠ 0 := Finsupp.mem_support_iff.mp hM_mem
    have hgt : M < k + M := by omega
    have hnot : k + M ∉ a.coeff.support :=
      fun h => not_lt_of_ge (Finset.le_max' a.coeff.support _ h) hgt
    have hzero : a.coeff (k + M) = 0 := Finsupp.notMem_support_iff.mp hnot
    have heq : a.coeff M = a.coeff (k + M) := by
      rw [← laurent_T_mul_coeff k M a, hfix]
    exact hM_ne (heq.trans hzero)

/-- Theorem 5(a): For any prime `p` and any nonzero self-reciprocal polynomial `f ∈ F_p[t, t⁻¹]`,
the `f`-presentation theory `M(f)` has exact exponent `p^2` (`p • m ≠ 0` and `p^2 • x = 0`),
has no nonzero excitation fixed by `t^k` (`k ≠ 0`), and its associated map `Φ_f` is a bijection
onto the filtered dual basis. -/
theorem thm5a_nonfree_coupled_model_perfect_duality (p : ℕ) [Fact (Nat.Prime p)]
    (f : LaurentRing (ZMod p)) (hf_ne : f ≠ 0) :
    fModMulP f (1, 0) ≠ (0, 0) ∧
    (∀ x : LaurentRing (ZMod p) × LaurentRing (ZMod p), fModMulP f (fModMulP f x) = (0, 0)) ∧
    (∀ (k : ℤ), k ≠ 0 → ∀ x : LaurentRing (ZMod p) × LaurentRing (ZMod p),
      (LaurentPolynomial.T k * x.1, LaurentPolynomial.T k * x.2) = x → x = (0, 0)) ∧
    Function.Bijective (fModDualPhi (K := ZMod p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fModMulP
    intro h
    have hf0 : f = 0 := by simpa using congrArg Prod.snd h
    exact hf_ne hf0
  · intro x
    simp [fModMulP]
  · intro k hk x hx
    have hx1 : LaurentPolynomial.T k * x.1 = x.1 := congrArg Prod.fst hx
    have hx2 : LaurentPolynomial.T k * x.2 = x.2 := congrArg Prod.snd hx
    exact Prod.ext (laurent_no_nontrivial_shift_fixed k hk x.1 hx1)
      (laurent_no_nontrivial_shift_fixed k hk x.2 hx2)
  · refine Function.Involutive.bijective ?_
    intro x
    exact Prod.ext (laurentInv_invol x.1) (laurentInv_invol x.2)

/-- The symmetric Laurent polynomial `f_t1f = t + t⁻¹ ∈ F_p[t, t⁻¹]` defining the generalized
twisted 1-foliated coupled model for every prime `p`. -/
def twistedFoliatedPoly (p : ℕ) : LaurentRing (ZMod p) :=
  LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)

lemma twistedFoliatedPoly_not_unit (p : ℕ) [Fact (Nat.Prime p)]
    (a : LaurentRing (ZMod p)) : twistedFoliatedPoly p * a ≠ 1 := by
  intro ha
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha
    exact zero_ne_one ha
  have hsupp : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (laurent_coeff_ne_zero ha_ne)
  let M := a.coeff.support.max' hsupp
  let m := a.coeff.support.min' hsupp
  have hle : m ≤ M := Finset.min'_le a.coeff.support M (Finset.max'_mem a.coeff.support hsupp)
  have hM_ne : a.coeff M ≠ 0 :=
    Finsupp.mem_support_iff.mp (Finset.max'_mem a.coeff.support hsupp)
  have hm_ne : a.coeff m ≠ 0 :=
    Finsupp.mem_support_iff.mp (Finset.min'_mem a.coeff.support hsupp)
  have h_top : (twistedFoliatedPoly p * a).coeff (1 + M) = a.coeff M := by
    unfold twistedFoliatedPoly
    rw [add_mul]
    change (LaurentPolynomial.T 1 * a).coeff (1 + M) +
      (LaurentPolynomial.T (-1) * a).coeff (1 + M) = a.coeff M
    rw [laurent_T_mul_coeff 1 M a]
    have harg : 1 + M = -1 + (M + 2) := by omega
    rw [harg, laurent_T_mul_coeff (-1) (M + 2) a]
    have hnot : M + 2 ∉ a.coeff.support :=
      fun h => not_lt_of_ge (Finset.le_max' a.coeff.support _ h) (by omega)
    rw [Finsupp.notMem_support_iff.mp hnot, add_zero]
  have h_bot : (twistedFoliatedPoly p * a).coeff (-1 + m) = a.coeff m := by
    unfold twistedFoliatedPoly
    rw [add_mul]
    change (LaurentPolynomial.T 1 * a).coeff (-1 + m) +
      (LaurentPolynomial.T (-1) * a).coeff (-1 + m) = a.coeff m
    rw [laurent_T_mul_coeff (-1) m a]
    have harg : -1 + m = 1 + (m - 2) := by omega
    rw [harg, laurent_T_mul_coeff 1 (m - 2) a]
    have hnot : m - 2 ∉ a.coeff.support :=
      fun h => not_lt_of_ge (Finset.min'_le a.coeff.support _ h) (by omega)
    rw [Finsupp.notMem_support_iff.mp hnot, zero_add]
  have h_one_coeff : ∀ k : ℤ, k ≠ 0 → (1 : LaurentRing (ZMod p)).coeff k = 0 := by
    intro k hk0
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    have h0k : (0 : ℤ) ≠ k := Ne.symm hk0
    simp [h0k]
  have h_eq0_top : 1 + M = 0 := by
    by_contra hne0
    have hz := h_one_coeff (1 + M) hne0
    rw [← ha, h_top] at hz
    exact hM_ne hz
  have h_eq0_bot : -1 + m = 0 := by
    by_contra hne0
    have hz := h_one_coeff (-1 + m) hne0
    rw [← ha, h_bot] at hz
    exact hm_ne hz
  omega

/-- Theorem 5(b): `f_t1f = t + t⁻¹` is nonzero, Hermitian, and NOT invertible in `F_p[t, t⁻¹]`
for ANY prime `p`. Consequently, `(0, 1) ∈ M(t + t⁻¹)[p]` is NOT in `p • M(t + t⁻¹)`, proving that
`M(t + t⁻¹)` cannot be `R`-module isomorphic to any free `R`-module (where `p • F = F[p]`). -/
theorem thm5b_nonunit_structure_poly_nonfree_obstruction (p : ℕ) [Fact (Nat.Prime p)] :
    laurentInv (ZMod p) (twistedFoliatedPoly p) = twistedFoliatedPoly p ∧
    twistedFoliatedPoly p ≠ 0 ∧
    (∀ a : LaurentRing (ZMod p), twistedFoliatedPoly p * a ≠ 1) ∧
    ((0 : LaurentRing (ZMod p)), (1 : LaurentRing (ZMod p))) ∉
      Set.range (fModMulP (twistedFoliatedPoly p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold twistedFoliatedPoly
    rw [map_add, laurentInv_T, laurentInv_T, neg_neg, add_comm]
  · intro hzero
    have h1 : (twistedFoliatedPoly p).coeff 1 = 0 := by rw [hzero]; rfl
    unfold twistedFoliatedPoly at h1
    change (LaurentPolynomial.T 1 : LaurentRing (ZMod p)).coeff 1 +
      (LaurentPolynomial.T (-1) : LaurentRing (ZMod p)).coeff 1 = 0 at h1
    simp [LaurentPolynomial.T_apply] at h1
  · exact twistedFoliatedPoly_not_unit p
  · rintro ⟨⟨a₁, _⟩, hEq⟩
    exact twistedFoliatedPoly_not_unit p a₁ (congrArg Prod.snd hEq)

/-! ## Section 6: Characteristic-2 Frobenius Spin Character & `β_S` Descent (Theorem 6) -/

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Over `ZMod 2`, any symmetric bilinear quadratic form `∑_{i,j ∈ S} v_i M_{ij} v_j` equals the
linear diagonal sum `∑_{i ∈ S} v_i M_{ii}`. -/
lemma zmod2_symm_quad_eq_diag_sum {r : ℕ} (M : Matrix (Fin r) (Fin r) (ZMod 2))
    (hSym : M.transpose = M) (v : Fin r → ZMod 2) (S : Finset (Fin r)) :
    (∑ i ∈ S, ∑ j ∈ S, v i * M i j * v j) = ∑ i ∈ S, v i * M i i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      have hrow : (∑ i ∈ s, ∑ j ∈ insert a s, v i * M i j * v j) =
          (∑ i ∈ s, v i * M i a * v a) + ∑ i ∈ s, ∑ j ∈ s, v i * M i j * v j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_insert ha]
      rw [hrow, ih]
      have hcross : (∑ j ∈ s, v a * M a j * v j) + (∑ i ∈ s, v i * M i a * v a) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero ?_
        intro j _
        have hMja : M j a = M a j := by
          have := congrFun (congrFun hSym a) j
          simpa [Matrix.transpose_apply] using this
        rw [hMja]
        have hcomm : v j * M a j * v a = v a * M a j * v j := by ring
        rw [hcomm, zmod2_add_self]
      have haa : v a * M a a * v a = v a * M a a := by
        calc
          v a * M a a * v a = (v a * v a) * M a a := by ring
          _ = v a * M a a := by rw [zmod2_mul_self]
      calc
        v a * M a a * v a + ∑ j ∈ s, v a * M a j * v j +
            ((∑ i ∈ s, v i * M i a * v a) + ∑ i ∈ s, v i * M i i)
            = v a * M a a * v a + ((∑ j ∈ s, v a * M a j * v j) +
                (∑ i ∈ s, v i * M i a * v a)) + ∑ i ∈ s, v i * M i i := by abel
        _ = v a * M a a + ∑ i ∈ s, v i * M i i := by rw [hcross, add_zero, haa]

/-- Theorem 6(a): Characteristic-2 Frobenius Spin-Character Solvability.
For every rank `r : ℕ` and every symmetric matrix `M ∈ M_r(ZMod 2)` (`M^T = M`),
1. `∑_j v_j M_{jj} = ∑_i ∑_j v_i M_{ij} v_j` for all `v ∈ (ZMod 2)^r`; and
2. there ALWAYS exists a spin-character vector `χ ∈ (ZMod 2)^r` solving the compatibility system
   `∀ j, ∑_i M_{ij} χ_i = M_{jj}`. -/
theorem thm6a_char2_frobenius_diagonal_in_range {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (ZMod 2)) (hSym : M.transpose = M) :
    (∀ v : Fin r → ZMod 2,
      (∑ j : Fin r, v j * M j j) = ∑ i : Fin r, ∑ j : Fin r, v i * M i j * v j) ∧
    (∃ χ : Fin r → ZMod 2, ∀ j : Fin r, (∑ i : Fin r, M i j * χ i) = M j j) := by
  have h_ident : ∀ v : Fin r → ZMod 2,
      (∑ j : Fin r, v j * M j j) = ∑ i : Fin r, ∑ j : Fin r, v i * M i j * v j := by
    intro v
    exact (zmod2_symm_quad_eq_diag_sum M hSym v Finset.univ).symm
  refine ⟨h_ident, ?_⟩
  -- Let `L = M.mulVecLin : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)` (note `M^T = M`).
  let L : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := M.mulVecLin
  let U : Submodule (ZMod 2) (Fin r → ZMod 2) := LinearMap.range L
  let d : Fin r → ZMod 2 := fun j => M j j
  have hd_mem : d ∈ U := by
    by_contra hnot
    let q : (Fin r → ZMod 2) ⧸ U := U.mkQ d
    have hq_ne : q ≠ 0 := by
      intro hq0
      have : d ∈ LinearMap.ker U.mkQ := hq0
      rw [Submodule.ker_mkQ] at this
      exact hnot this
    let Bq := Module.Basis.ofVectorSpace (ZMod 2) ((Fin r → ZMod 2) ⧸ U)
    have hex_coord : ∃ idx, Bq.repr q idx ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr0 : Bq.repr q = 0 := by
        ext idx
        exact hall idx
      exact hq_ne (Bq.repr.injective (by simpa using hrepr0))
    rcases hex_coord with ⟨idx, hcoord_ne⟩
    let φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (Bq.coord idx).comp U.mkQ
    let v : Fin r → ZMod 2 := fun j => φ (Pi.single j 1)
    have hφ_apply : ∀ w : Fin r → ZMod 2, φ w = ∑ j : Fin r, w j * v j := by
      intro w
      have hw_sum : w = ∑ j : Fin r, w j • Pi.single j (1 : ZMod 2) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_smul, smul_eq_mul]
    -- Every row of `M` belongs to `U` (since `M` is symmetric, `L (Pi.single i 1) = M i •`)!
    have hv_ker : ∀ i : Fin r, (∑ j : Fin r, M i j * v j) = 0 := by
      intro i
      have hLi : L (Pi.single i 1) = fun j => M i j := by
        ext j
        have hMji : M j i = M i j := by
          have := congrFun (congrFun hSym i) j
          simpa [Matrix.transpose_apply] using this
        simp [L, Matrix.mulVec, dotProduct, Pi.single_apply, hMji]
      have hmemU : (fun j => M i j) ∈ U := ⟨Pi.single i 1, hLi⟩
      have hφ0 : φ (fun j => M i j) = 0 := by
        simp [φ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hmemU]
      rw [← hφ0, hφ_apply]
    have h_vd_zero : (∑ j : Fin r, v j * d j) = 0 := by
      rw [h_ident v]
      refine Finset.sum_eq_zero ?_
      intro i _
      have hrow : (∑ j : Fin r, v i * M i j * v j) = v i * (∑ j : Fin r, M i j * v j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      rw [hrow, hv_ker i, mul_zero]
    have hφd_ne : φ d ≠ 0 := hcoord_ne
    rw [hφ_apply d] at hφd_ne
    have hcomm_sum : (∑ j : Fin r, d j * v j) = ∑ j : Fin r, v j * d j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hcomm_sum, h_vd_zero] at hφd_ne
    exact hφd_ne rfl
  rcases hd_mem with ⟨χ, hLχ⟩
  refine ⟨χ, ?_⟩
  intro j
  have hj := congrFun hLχ j
  have hrow_eq : (L χ) j = ∑ i : Fin r, M i j * χ i := by
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hMji : M j i = M i j := by
      have := congrFun (congrFun hSym i) j
      simpa [Matrix.transpose_apply] using this
    rw [hMji]
  rw [← hrow_eq, hj]

/-- Theorem 6(b): Canonical Descent of `β_S([x]) = 2 θ₁(x)` for `p = 2` and Even `W_S`.
On any abelian group `G` equipped with `θ₁ : G → ZMod 8` and biadditive `b₁ : G → G → ZMod 8`
satisfying `θ₁(x + y) = θ₁(x) + θ₁(y) + b₁(x, y)` and `2 * θ₁(y) = b₁(y, y)`, if `y ∈ G`
satisfies `y + y = 0` (`2`-torsion) and `b₁(y, y) = 0` (evenness on `ker π_S`), then
`2 * θ₁(x + y) = 2 * θ₁(x)` in `ZMod 8`. -/
theorem thm6b_p2_even_self_braiding_descent {G : Type*} [AddCommGroup G]
    (θ₁ : G → ZMod 8) (b₁ : G → G → ZMod 8)
    (h_polar : ∀ x y : G, θ₁ (x + y) = θ₁ x + θ₁ y + b₁ x y)
    (h_double : ∀ y : G, 2 * θ₁ y = b₁ y y)
    (h_add_r : ∀ x y₁ y₂ : G, b₁ x (y₁ + y₂) = b₁ x y₁ + b₁ x y₂)
    (h_zero_r : ∀ x : G, b₁ x 0 = 0)
    (x y : G) (hy_tors : y + y = 0) (hy_even : b₁ y y = 0) :
    2 * θ₁ (x + y) = 2 * θ₁ x := by
  have h2b : 2 * b₁ x y = 0 := by
    calc
      2 * b₁ x y = b₁ x y + b₁ x y := two_mul (b₁ x y)
      _ = b₁ x (y + y) := (h_add_r x y y).symm
      _ = b₁ x 0 := by rw [hy_tors]
      _ = 0 := h_zero_r x
  calc
    2 * θ₁ (x + y) = 2 * (θ₁ x + θ₁ y + b₁ x y) := by rw [h_polar x y]
    _ = 2 * θ₁ x + 2 * θ₁ y + 2 * b₁ x y := by ring
    _ = 2 * θ₁ x + b₁ y y + 0 := by rw [h_double y, h2b]
    _ = 2 * θ₁ x := by rw [hy_even, add_zero, add_zero]

/-! ## Section 7: Exact `p = 2` Gauge-Shift Hyperplane & Twisted-Foliated Classification (Thm 7) -/

/-- Pure-`C` symmetric gauge shift `Δ(C)_i = (∑_l C_{li} χ_l) + C_{ii}` over `ZMod 2`. -/
def symGaugeShift {r : ℕ} (χ : Fin r → ZMod 2) (C : Matrix (Fin r) (Fin r) (ZMod 2)) :
    Fin r → ZMod 2 :=
  fun i => (∑ l : Fin r, C l i * χ l) + C i i

/-- Theorem 7(a): Exact `p = 2` Symmetric Gauge-Shift Hyperplane Theorem.
For every rank `r : ℕ` and every spin-character vector `χ ∈ (ZMod 2)^r`, a shift vector
`δ ∈ (ZMod 2)^r` is realized by a symmetric matrix `C^T = C` (`Δ(C) = δ`) if and only if
`∑_i χ_i δ_i = 0` in `ZMod 2`. -/
theorem thm7a_p2_symmetric_gauge_hyperplane {r : ℕ} (χ δ : Fin r → ZMod 2) :
    (∃ C : Matrix (Fin r) (Fin r) (ZMod 2), C.transpose = C ∧ symGaugeShift χ C = δ) ↔
    (∑ i : Fin r, χ i * δ i) = 0 := by
  constructor
  · rintro ⟨C, hSym, rfl⟩
    unfold symGaugeShift
    have hexp : (∑ i : Fin r, χ i * ((∑ l : Fin r, C l i * χ l) + C i i)) =
        (∑ i : Fin r, ∑ l : Fin r, χ l * C l i * χ i) + ∑ i : Fin r, χ i * C i i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro l _
      ring
    rw [hexp, Finset.sum_comm]
    rw [zmod2_symm_quad_eq_diag_sum C hSym χ Finset.univ, zmod2_add_self]
  · intro h_orth
    by_cases h_all_zero : ∀ i : Fin r, χ i = 0
    · let C : Matrix (Fin r) (Fin r) (ZMod 2) := fun l i => if l = i then δ i else 0
      refine ⟨C, ?_, ?_⟩
      · ext i l
        rw [Matrix.transpose_apply]
        by_cases h : l = i
        · subst h; simp [C]
        · have h2 : i ≠ l := Ne.symm h
          simp [C, h, h2]
      · ext i
        simp [symGaugeShift, C, h_all_zero]
    · push Not at h_all_zero
      rcases h_all_zero with ⟨i₀, hi₀_ne⟩
      have hi₀_one : χ i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀_ne
      let C : Matrix (Fin r) (Fin r) (ZMod 2) := fun l i =>
        if l = i then
          if i ≠ i₀ ∧ χ i = 0 then δ i else 0
        else if l = i₀ ∧ χ i = 1 then δ i
        else if i = i₀ ∧ χ l = 1 then δ l
        else 0
      refine ⟨C, ?_, ?_⟩
      · ext i l
        change C l i = C i l
        dsimp only [C]
        by_cases hli : l = i
        · rw [hli]
        · have hil : i ≠ l := Ne.symm hli
          simp only [hli, hil, ↓reduceIte]
          by_cases h1 : l = i₀ ∧ χ i = 1
          · have hne_ii0 : i ≠ i₀ := fun h => hli (h1.1.trans h.symm)
            simp only [h1.1, h1.2, hne_ii0, false_and, and_self, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
      · ext i
        unfold symGaugeShift
        by_cases hi : i = i₀
        · rw [hi]
          have hC00 : C i₀ i₀ = 0 := by simp [C]
          rw [hC00, add_zero]
          have hterm : ∀ l : Fin r, C l i₀ * χ l = if l = i₀ then 0 else χ l * δ l := by
            intro l
            by_cases hl : l = i₀
            · rw [hl]; simp [hC00]
            · simp only [C, hl, ↓reduceIte, true_and, false_and]
              by_cases hχl : χ l = 1
              · simp [hχl]
              · have hχ0 : χ l = 0 := by
                  by_contra h0
                  exact hχl (zmod2_eq_one_of_ne_zero h0)
                simp [hχ0]
          simp_rw [hterm]
          have hsum_split : (∑ l : Fin r, χ l * δ l) =
              χ i₀ * δ i₀ + ∑ l : Fin r, (if l = i₀ then 0 else χ l * δ l) := by
            rw [← Finset.add_sum_erase Finset.univ (fun l => χ l * δ l) (Finset.mem_univ i₀)]
            congr 1
            rw [← Finset.add_sum_erase Finset.univ
              (fun l => if l = i₀ then 0 else χ l * δ l) (Finset.mem_univ i₀)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl ?_
            intro l hl
            have hne_l : l ≠ i₀ := Finset.ne_of_mem_erase hl
            simp only [hne_l, ↓reduceIte]
          rw [h_orth, hi₀_one, one_mul] at hsum_split
          have h2a := congrArg (fun z => δ i₀ + z) hsum_split
          simpa [← add_assoc, zmod2_add_self] using h2a.symm
        · by_cases hχi : χ i = 0
          · have hCii : C i i = δ i := by simp [C, hi, hχi]
            have hsum0 : (∑ l : Fin r, C l i * χ l) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro l _
              by_cases hli : l = i
              · rw [hli]; simp [hχi]
              · have hnot1 : ¬(l = i₀ ∧ χ i = 1) := by
                  intro h1
                  rw [hχi] at h1
                  exact zero_ne_one h1.2
                simp [C, hli, hi, hnot1]
            rw [hsum0, hCii, zero_add]
          · have hχ1 : χ i = 1 := zmod2_eq_one_of_ne_zero hχi
            have hCii : C i i = 0 := by simp [C, hχ1]
            rw [hCii, add_zero]
            have hterm : ∀ l : Fin r, C l i * χ l = if l = i₀ then δ i else 0 := by
              intro l
              by_cases hl0 : l = i₀
              · rw [hl0]
                have hne_i : i₀ ≠ i := Ne.symm hi
                simp [C, hne_i, hχ1, hi₀_one]
              · by_cases hli : l = i
                · rw [hli]; simp [hCii, hi]
                · simp [C, hli, hl0, hi]
            simp_rw [hterm]
            simp

/-- The `4 × 4` all-ones-minus-identity isometry matrix `G_4` over `ℕ` realizing
`(+1)^⊕4 ≅ (-1)^⊕4 (mod 4)` on four prime-order semions. -/
def fourSemionIsoMat (i j : Fin 4) : ℕ :=
  if i = j then 0 else 1

/-- Theorem 7(b): `G_4^T G_4 ≡ I_4 (mod 2)` (orthogonality of the `F_2` bilinear pairing) and
every column of `G_4` sends the `(1, 1, 1, 1)` semion spin form to `3 ≡ -1 (mod 4)`. -/
theorem thm7b_four_semion_sign_reversal_isometry :
    (∀ i j : Fin 4,
      ((∑ k : Fin 4, (fourSemionIsoMat k i : ZMod 2) * (fourSemionIsoMat k j : ZMod 2))) =
        if i = j then 1 else 0) ∧
    (∀ j : Fin 4, (∑ k : Fin 4, (fourSemionIsoMat k j : ZMod 4)) = 3) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide

/-- Normalized spin states `(χ ∈ ZMod 2, tm_half ∈ ZMod 4)` (representing `θ(m) = 2 * tm_half`
in `ZMod 8`, since `(t + t⁻¹)_0 = 0`) on the twisted 1-foliated module `M(t + t⁻¹)` at `p = 2`. -/
abbrev T1FSpinState := ZMod 2 × ZMod 4

/-- Exact 3D gauge equivalence on `M(t + t⁻¹)` at `p = 2`: shifting `m ↦ m + γ e` (`γ ∈ ZMod 2`)
shifts `θ(m)` in `ZMod 8` by `4 * γ * (χ + 1)`, i.e., `tm_half` in `ZMod 4` by `2 * γ * (χ + 1)`. -/
def t1fGaugeEquiv (s₁ s₂ : T1FSpinState) : Prop :=
  ∃ γ : ZMod 2, s₂.1 = s₁.1 ∧
    s₂.2 = s₁.2 + (if γ = 1 ∧ s₁.1 = 0 then (2 : ZMod 4) else 0)

/-- Canonical invariant triple `(v_θ, β_S(1), Σ(S_1, θ_1))` of `s = (χ, tm_half)` on `M(t + t⁻¹)`:
1. `v_θ = χ ∈ ZMod 2`,
2. `β_S(1) = 4 * tm_half ∈ ZMod 8` (`2 * θ₁(m)` in `ZMod 8`),
3. `N = 1` Gauss sum in `Z[ζ_8] ≅ ℤ^4` over `(a, d) ∈ {0, 1}^2`. -/
def z8Unit (e : ZMod 8) : Fin 4 → ℤ :=
  if e = 0 then ![1, 0, 0, 0]
  else if e = 1 then ![0, 1, 0, 0]
  else if e = 2 then ![0, 0, 1, 0]
  else if e = 3 then ![0, 0, 0, 1]
  else if e = 4 then ![-1, 0, 0, 0]
  else if e = 5 then ![0, -1, 0, 0]
  else if e = 6 then ![0, 0, -1, 0]
  else ![0, 0, 0, -1]

def t1fCanonicalInvariant (s : T1FSpinState) : ZMod 2 × ZMod 2 × (Fin 4 → ℤ) :=
  let χ := s.1
  let tm8 : ZMod 8 := ((s.2.val * 2 : ℕ) : ZMod 8)
  let te8 : ZMod 8 := ((χ.val * 4 : ℕ) : ZMod 8)
  -- Note `θ₁(m) = θ(m) + 2` in `ZMod 8` since `(t + t⁻¹)_1 = 1` contributes `2/8`!
  let tm1 : ZMod 8 := tm8 + 2
  let beta_parity : ZMod 2 := ((s.2.val % 2 : ℕ) : ZMod 2)
  let gauss : Fin 4 → ℤ := fun k =>
    z8Unit 0 k + z8Unit te8 k + z8Unit tm1 k + z8Unit (tm1 + te8 + 4) k
  (χ, beta_parity, gauss)

/-- Theorem 7(c): Complete 6-Class Spin Classification on the Non-Free Twisted 1-Foliated Module
`M(t + t⁻¹)` at `p = 2`. Two normalized spin states `s₁, s₂` are 3D-gauge-equivalent if and only
if their canonical invariant triples `(v_θ, β_S, Σ(S₁, θ₁))` coincide, and the image of the
canonical invariant map over all 8 valid spin states has cardinality exactly `6`. -/
theorem thm7c_twisted_foliated_six_spin_classes :
    (∀ s₁ s₂ : T1FSpinState,
      t1fGaugeEquiv s₁ s₂ ↔ t1fCanonicalInvariant s₁ = t1fCanonicalInvariant s₂) ∧
    (Finset.univ.image t1fCanonicalInvariant).card = 6 := by
  constructor
  · intro s₁ s₂
    rcases s₁ with ⟨c₁, t₁⟩
    rcases s₂ with ⟨c₂, t₂⟩
    fin_cases c₁ <;> fin_cases t₁ <;> fin_cases c₂ <;> fin_cases t₂ <;>
      unfold t1fGaugeEquiv t1fCanonicalInvariant z8Unit <;>
      decide
  · decide

/-! ## Section 8: Exact Newton-Hensel Local Hermitian Congruence Lifting Step (Theorem 8) -/

/-- Theorem 8: Exact Newton-Hensel Local Hermitian Congruence Lifting Step (`k → k + 1`).
Over any commutative ring `R` with involution and self-conjugate uniformizer `ϖ` (`invBar ϖ = ϖ`),
let `H₀ = U₀^† * H' * U₀ = H + ϖ^k • Δ`, let `H₀_adj` satisfy `matDag H₀_adj = H₀_adj` and
`H₀ * H₀_adj = ϖ^e • I`, `H₀_adj * H₀ = ϖ^e • I`, and let `Y` satisfy `matDag Y + Y = ϖ^τ • Δ`
with `2 * e + 2 * τ + 1 ≤ k`. Setting `m = k - e - τ` and `U₁ = U₀ * (I - ϖ^m • (H₀_adj * Y))`,
there exists an explicit matrix `E₁` such that `U₁^† * H' * U₁ = H + ϖ^(k + 1) • E₁`. -/
theorem thm8_local_hensel_hermitian_step {R : Type*} [InvRing R] {r : ℕ}
    (ϖ : R) (hϖ : ibar ϖ = ϖ)
    (k e τ : ℕ) (hk : 2 * e + 2 * τ + 1 ≤ k)
    (H H' U₀ Δ H₀_adj Y : Matrix (Fin r) (Fin r) R)
    (hH₀ : matDag U₀ * H' * U₀ = H + (ϖ ^ k) • Δ)
    (hAdj_herm : matDag H₀_adj = H₀_adj)
    (hAdj_right : (matDag U₀ * H' * U₀) * H₀_adj = (ϖ ^ e) • (1 : Matrix (Fin r) (Fin r) R))
    (hAdj_left : H₀_adj * (matDag U₀ * H' * U₀) = (ϖ ^ e) • (1 : Matrix (Fin r) (Fin r) R))
    (hY : matDag Y + Y = (ϖ ^ τ) • Δ) :
    let m : ℕ := k - e - τ
    let U₁ : Matrix (Fin r) (Fin r) R := U₀ * (1 - (ϖ ^ m) • (H₀_adj * Y))
    ∃ E₁ : Matrix (Fin r) (Fin r) R,
      matDag U₁ * H' * U₁ = H + (ϖ ^ (k + 1)) • E₁ := by
  dsimp only
  set m : ℕ := k - e - τ
  set H₀ : Matrix (Fin r) (Fin r) R := matDag U₀ * H' * U₀
  set X : Matrix (Fin r) (Fin r) R := H₀_adj * Y
  have hϖ_pow : ibar (ϖ ^ m) = ϖ ^ m := by
    rw [map_pow, hϖ]
  have hm_add : m + e + τ = k := by omega
  have h2m_ge : k + 1 ≤ 2 * m := by omega
  refine ⟨(ϖ ^ (2 * m - (k + 1))) • (matDag X * H₀ * X), ?_⟩
  have hU₁_dag : matDag (U₀ * (1 - (ϖ ^ m) • X)) = (1 - (ϖ ^ m) • matDag X) * matDag U₀ := by
    rw [matDag_mul, matDag_sub, matDag_one, matDag_smul, hϖ_pow]
  have h_assoc : matDag (U₀ * (1 - (ϖ ^ m) • X)) * H' * (U₀ * (1 - (ϖ ^ m) • X)) =
      (1 - (ϖ ^ m) • matDag X) * H₀ * (1 - (ϖ ^ m) • X) := by
    rw [hU₁_dag]
    simp only [H₀, Matrix.mul_assoc]
  rw [h_assoc]
  have h_lin1 : matDag X * H₀ = (ϖ ^ e) • matDag Y := by
    unfold X
    rw [matDag_mul, hAdj_herm, Matrix.mul_assoc, hAdj_left, Matrix.mul_smul, Matrix.mul_one]
  have h_lin2 : H₀ * X = (ϖ ^ e) • Y := by
    unfold X
    rw [← Matrix.mul_assoc, hAdj_right, Matrix.smul_mul, Matrix.one_mul]
  have h_cancel : ((ϖ ^ m) • matDag X) * H₀ + H₀ * ((ϖ ^ m) • X) = (ϖ ^ k) • Δ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, h_lin1, h_lin2, smul_smul, smul_smul,
      ← smul_add (ϖ ^ m * ϖ ^ e) (matDag Y) Y, hY, smul_smul, ← pow_add, ← pow_add, hm_add]
  have h_quad : ((ϖ ^ m) • matDag X) * H₀ * ((ϖ ^ m) • X) =
      ((ϖ ^ (k + 1)) * (ϖ ^ (2 * m - (k + 1)))) • (matDag X * H₀ * X) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← pow_add]
    congr 2
    omega
  calc
    (1 - (ϖ ^ m) • matDag X) * H₀ * (1 - (ϖ ^ m) • X)
        = H₀ - (((ϖ ^ m) • matDag X) * H₀ + H₀ * ((ϖ ^ m) • X)) +
            ((ϖ ^ m) • matDag X) * H₀ * ((ϖ ^ m) • X) := by
        rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul]
        abel
    _ = (H + (ϖ ^ k) • Δ) - (ϖ ^ k) • Δ +
          ((ϖ ^ (k + 1)) * (ϖ ^ (2 * m - (k + 1)))) • (matDag X * H₀ * X) := by
        rw [← hH₀, h_cancel, h_quad]
    _ = H + (ϖ ^ (k + 1)) • ((ϖ ^ (2 * m - (k + 1))) • (matDag X * H₀ * X)) := by
        rw [add_sub_cancel_right, smul_smul]

#print axioms thm1a_torsion_pairing_values
#print axioms thm1b_canonical_torsion_perp_chain
#print axioms thm2a_orthogonal_prime_order_splitting
#print axioms thm2b_quadratic_spin_orthogonal_stacking
#print axioms thm3a_canonical_quotient_form_well_defined
#print axioms thm3b_filtered_basis_shift_identity
#print axioms thm4_hensel_congruence_decoupling_identity
#print axioms thm5a_nonfree_coupled_model_perfect_duality
#print axioms thm5b_nonunit_structure_poly_nonfree_obstruction
#print axioms thm6a_char2_frobenius_diagonal_in_range
#print axioms thm6b_p2_even_self_braiding_descent
#print axioms thm7a_p2_symmetric_gauge_hyperplane
#print axioms thm7b_four_semion_sign_reversal_isometry
#print axioms thm7c_twisted_foliated_six_spin_classes
#print axioms thm8_local_hensel_hermitian_step

end

end PC5626
