# Isometry Classification of Perfect Planon-Only Excitation Theories of Fusion Exponent $p^2$ (PC-5626)

**Author:** Bo Chen (University of Hong Kong)

This repository provides a complete mathematical classification, pure Python 3 standard-library verification suite, and Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization for OpenRSI Physics Problem `PC-5626` (*Isometry classification of perfect planon-only excitation theories of fusion exponent $p^2$*), posed from Wickenden, Shirley, Beaudry, and Hermele (*SciPost Phys.* **20**, 106, 2026; `arXiv:2506.21773`).

## Main Results

Let $p$ be any prime, $R = (\mathbb{Z}/p^2\mathbb{Z})[t, t^{-1}]$ and $A = R / pR \cong \mathbb{F}_p[t, t^{-1}]$ with involution $\overline{\sum_j c_j t^j} = \sum_j c_j t^{-j}$, fixed subring $A_0 = \mathbb{F}_p[u]$ ($u = t + t^{-1}$), and augmentation $\epsilon : A \to \mathbb{F}_p$ ($t \mapsto 1$). We classify all perfect finite-order abelian planon-only excitation theories $(S, \theta)$ of exponent $p^2$ up to $R$-linear isometry (explicitly allowing non-free $R$-modules) and establish complete deciding invariants:

1. **Canonical Filtration and Orthogonal Prime-Order Splitting (`Theorems 1–3`)**:
   Every perfect theory $(S, \theta)$ of exponent $p^2$ admits a canonical submodule chain $0 \subset pS \subseteq K \subseteq S[p] \subset S$ ($K = (S[p])^\perp$) whose subquotients $V_S = S / S[p] \cong A^r$ ($r \ge 1$), $K \cong A^r$, and $W_S = S[p] / K \cong A^s$ ($s \ge 0$) are free over $A$, carrying a canonical nondegenerate $A$-Hermitian form $H_S$ on $V_S$ ($\det H_S \in A_0 \setminus \{0\}$) and a canonical unimodular $A$-Hermitian form $B_{0,S}$ on $W_S$. Choosing any $A$-complement $W \subset S[p]$ splits $(S, \theta) = (S_{\mathrm{pure}}, \theta|_{S_{\mathrm{pure}}}) \perp (W, \theta|_W)$ orthogonally into a pure exponent-$p^2$ theory and a prime-order-$p$ decoupled 2D layer theory, with $S \cong \bigoplus_{i=1}^r M(f_i) \oplus A^s$ where $f_1 \mid \dots \mid f_r$ are the Smith normal form invariant factors of $H_S$.
2. **Decoupling Criterion and Coupled Non-Free 3D Realizations (`Theorems 4–5`)**:
   $(S, \theta)$ decouples into a stack of 2D layers if and only if $\det H_S \in A^\times$ (equivalently $S \cong R^r \oplus A^s$); in particular, every free-module perfect theory $S \cong R^r$ decouples for every prime $p \ge 2$ and rank $r \ge 1$. Conversely, every nondegenerate $A$-Hermitian matrix $H \in M_r(A)$ with $\det H \notin A^\times$ (such as $H = (t + t^{-1})$ for all primes $p \ge 2$) constructs an explicit non-free coupled 3D theory $(S_{\mathrm{pure}}(H), \theta)$.
3. **Odd-Prime Bijection and Closed-Form Deciding Invariants ($p \ge 3$, `Theorems 6 & 8`)**:
   For every odd prime $p \ge 3$, $(S, \theta) \mapsto ([V_S, H_S], [W_S, B_{0,S}])$ is a bijection onto pairs of a rank-$r \ge 1$ nondegenerate $A$-Hermitian lattice class and a rank-$s \ge 0$ unimodular $A$-Hermitian class, decided in closed form by
   $$\mathcal{I}_p(S, \theta) = \Big(r,\; s,\; \delta_0(W_S),\; [\det H_S] \in (A_0 \setminus \{0\}) / (\mathbb{F}_p^\times)^2,\; \mathrm{SNF}(H_S),\; \big(\delta_{+1, 2m}(H_S)\big)_{m \ge 0},\; \big(\delta_{-1, 2m}(H_S)\big)_{m \ge 0}\Big).$$
4. **Even-Prime Spin-Gauge Bijection, Newton-Hensel Lifting, and Deciding Invariants ($p = 2$, `Theorems 7 & 9`)**:
   For $p = 2$, Frobenius linearity over $\mathbb{F}_2$ guarantees $2^{\dim_{\mathbb{F}_2}\ker\epsilon(H_S)} \ge 1$ valid spin characters $v_\theta \in \overline{V}_S := V_S / (1+t)V_S$. Fixed-$(V_S, H_S)$ spin/splitting classes biject onto $(s, \pi(W_S), v_\theta, \beta_S \text{ [if }\pi(W_S)=\mathrm{even]}, \Gamma(S_1, \theta_1))$, and global isometry is decided over the finite quotient ring $A / (1 + t)^K A$ with $K = 2\operatorname{ord}_{1+t}(\det H_S) + 6$ via our Newton-Hensel local Hermitian congruence lifting theorem and Strong Approximation.

## One-to-One Correspondence Between Prose Claims and Lean 4 Declarations

All 15 formal theorems in `lean/PC5626PlanonExponentP2.lean` compile under `leanprover/lean4:v4.35.0` with `-DwarningAsError=true` and depend solely on standard foundations (`[propext, Classical.choice, Quot.sound]` or subsets). While the PID Smith normal form module decomposition, Djoković's prime-order constant-form reduction, and the $r \ge 2$ global function-field Strong Approximation and Jacobowitz local Jordan lattice theorems (`Theorems 8 & 9`) are proved analytically in `PROOF.md` and `paper.pdf` and cross-checked in `verify_pc5626.py`, Lean 4 machine-checks the 15 formal declarations below:

| Manuscript Theorem | Lean 4 Declaration (`lean/PC5626PlanonExponentP2.lean`) | Formalized Statement Scope |
| :--- | :--- | :--- |
| Theorem 1 (part 1) | `PC5626.thm1a_torsion_pairing_values` | $B(S[p], S) \subseteq R[p]$, $B(S, S[p]) \subseteq R[p]$, and $B(pS, S[p]) = 0$ |
| Theorem 1 (part 2) | `PC5626.thm1b_canonical_torsion_perp_chain` | Canonical inclusion chain $pS \subseteq (S[p])^\perp \subseteq S[p]$ under $p^2 = 0$ |
| Theorem 2 (part 1, $B$) | `PC5626.thm2a_orthogonal_prime_order_splitting` | Unique decomposition $S = W^\perp \oplus W$ and orthogonal splitting of $B$ |
| Theorem 2 (part 1, $\theta$) | `PC5626.thm2b_quadratic_spin_orthogonal_stacking` | Quadratic spin additivity $\theta(x + w) = \theta(x) + \theta(w)$ when $b(x, w) = 0$ |
| Theorem 1 (part 4) | `PC5626.thm3a_canonical_quotient_form_well_defined` | Invariance of $B \bmod R[p]$ under $S[p]$-shifts and $B(x, p z) = p B(x, z)$ |
| Theorem 3 | `PC5626.thm3b_filtered_basis_shift_identity` | Universal filtered-basis shift $B(m'_i, m'_j) = B(m_i, m_j) + p(c_{ij} + \overline{c_{ji}})$ |
| Theorem 4 | `PC5626.thm4_hensel_congruence_decoupling_identity` | Hensel congruence identity $U^\dagger(B_0 + p\Delta)U = B_0 + p(\Delta + Y^\dagger + Y)$ |
| Theorem 5 (parts 1–2) | `PC5626.thm5a_nonfree_coupled_model_perfect_duality` | Exact exponent $p^2$, $t^k$-aperiodicity, and filtered dual bijection for $M(f)$ |
| Theorem 5 (part 3) | `PC5626.thm5b_nonunit_structure_poly_nonfree_obstruction` | Non-invertibility of $t + t^{-1}$ in $\mathbb{F}_p[t, t^{-1}]$ and $M(t+t^{-1})[p] \neq p M(t+t^{-1})$ |
| Theorem 5 ($p = 2$) | `PC5626.thm6a_char2_frobenius_diagonal_in_range` | Frobenius identity $v^T M v = \sum_j v_j M_{jj}$ and $\exists \chi,\; M \chi = \operatorname{diag}(M)$ over $\mathbb{F}_2$ |
| Theorem 7 (part 3) | `PC5626.thm6b_p2_even_self_braiding_descent` | Canonical descent $2\theta_1(x + y) = 2\theta_1(x)$ in $\mathbb{Z}/8\mathbb{Z}$ for even $\ker \pi_S$ |
| Theorem 7 (sufficiency) | `PC5626.thm7a_p2_symmetric_gauge_hyperplane` | Exact characterization $\{\Delta(C) : C^T = C\} = \chi^\perp$ over $\mathbb{F}_2^r$ |
| Theorem 7 ($W_S$ forms) | `PC5626.thm7b_four_semion_sign_reversal_isometry` | Four-semion isometry $G_4^T G_4 \equiv I_4 \pmod 2$ sending $(+1)^{\oplus 4} \to (-1)^{\oplus 4} \pmod 4$ |
| Theorem 7 ($M(t+t^{-1})$) | `PC5626.thm7c_twisted_foliated_six_spin_classes` | Exact 6-class bijection of $(v_\theta, \beta_S, \Sigma(S_1, \theta_1))$ on $M(t + t^{-1})$ at $p = 2$ |
| Theorem 9 (Lemma 1) | `PC5626.thm8_local_hensel_hermitian_step` | Exact Newton-Hensel Hermitian lifting step $\varpi^k \to \varpi^{k+1}$ for $k \ge 2e + 2\tau + 1$ |

## Repository Manifest

- `PROOF.md`: Self-contained mathematical proof of Theorems 1–9.
- `paper.tex` and `paper.pdf` (mirrored at `paper/main.tex` and `paper/main.pdf`): Publication manuscript compiled with deterministic metadata-omitted PDF output.
- `AI_TRAJECTORY.md`, `trace/README.md`, and `trace/session_trace.jsonl`: Sanitized chronological AI trajectory summary and session event log.
- `verify_pc5626.py` and `check_output.txt`: Pure Python 3 standard-library verification script (`< 10s` runtime, compatible with Python 3.9+ under `-I -B -W error`) including six negative tamper controls and reference output.
- `lean/PC5626PlanonExponentP2.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, and `lean_verification.log`: Lean 4 (`v4.35.0`) formalization, Lake manifest and configuration, and build log.
- `CITATION.cff` and `SHA256SUMS`: Citation metadata and SHA-256 checksum manifest.

## Reproduction Instructions

1. **Python Standard-Library Verification**:
   ```bash
   python3 -I -B -W error verify_pc5626.py
   ```
   Compare standard output against `check_output.txt`.

2. **Lean 4 (`v4.35.0`) Formal Verification**:
   ```bash
   cd lean && lake build
   lake env lean -DwarningAsError=true PC5626PlanonExponentP2.lean
   ```
