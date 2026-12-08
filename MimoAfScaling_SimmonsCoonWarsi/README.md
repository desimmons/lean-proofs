# Validation of arXiv:1508.01773 (v4)

Simmons, Coon, Warsi, *Capacity and Power Scaling Laws for Finite Antenna MIMO
Amplify-and-Forward Relay Networks*, IEEE Trans. IT 2016.

## Verdict

All main results are correct, including the scaling laws of Theorem 2 and Lemma 2(A).
Most issues are minor: off-by-one errors in eqs. (54) and (66), missing factors,
an overstated Corollary 1, and two over-strong claims in Lemma 2(B).
Two are substantive. The published proof of Theorem 2(A) applies Lidskii's
inequality to non-Hermitian matrices, and Theorem 1 holds only if `X₀` may depend
on ω. Both are repaired below.

Severity: **E** = wrong statement, **G** = gap in a proof (the statement survives), **T** = typo.

| # | Where | Sev. | Issue | Fix |
|---|---|---|---|---|
| 1 | Eq. (54) | E | The sum (52) has `j−i` terms, not `j−i+1`. The lower bound fails: `d=2,i=1,j=2` gives `φ̄=1 < 2`. | `(j−i)/(d−i) ≤ φ̄_{i,j} ≤ (j−i)/(d−j+1)` (`Harmonic.lean: S_bounds`, `paper_eq54_lower_false`) |
| 2 | Eq. (66) | E | Same off-by-one: `H_{d−1}−H_{d−i}` has `i−1` terms. | `e^{n(i−1)/(d−1)} ≤ e^{n(H_{d−1}−H_{d−i})} ≤ e^{n(i−1)/(d−i+1)}` |
| 3 | Corollary 1 | E | "`λ_i>0>λ_j` only possible when `d=O(1)`" is false. For any `d`, choose `L(α²μ) ∈ (−ψ(d−i+1), −ψ(d−j+1))`. | True content: the admissible window for `L` has width `φ̄_{i,j}=Θ(1/d)` (`corollary1_fails`, `S_bounds`) |
| 4 | Lemma 2(B), (111) | E | `lim (1/n) log(α_n² n₀/p₀) = 0` and `lim (1/n) log(p_n/p₀) ≥ 0` do not follow. With fixed gain and `p_j = p₀e^{−j}`, the limit is `−1`. | Drop the `0` from the max, or add an assumption such as `liminf (1/n) log p_n ≥ 0` |
| 5 | Lemma 2(B) | E | "Equality only when `n₀=0`" is false. With `p_j = p₀e^{cj}`, `c>0`, the loss `log(1+n₀/(μp_{j−1}))→0`, so (114) holds with equality. | Equality holds iff `(1/n)Σ log(1+n₀/(μ_j p_{j−1})) → 0` |
| 6 | Thm 1 / App. A | G | (a) In (76), the "clearly" covers the only nontrivial step. (b) (80) says "Y contains A", which is false (`Y∩A=∅`). (c) Claim 3 covers `i≤k`, but Claim 2 also needs `i=k+1`. (d) `X₀` depends on ω. For a deterministic `X₀` and Gaussian `A_i`, the exponent is `λ_{A,1}` a.s. (Furstenberg–Kifer), so the theorem is false for deterministic `X₀`. | Read it as "for a.e. ω ∃ `X₀(ω)`". Proof: `AffineLevel.lean: theorem1_core` (see below) |
| 7 | Lemma 1 / App. B | G | Replacing `R_n` by `−R_n` at a single time preserves only the law of `X_n` at that time, not the joint law of the sequence `(X_n)`. A.s. limits depend on the joint law. Symmetry of `R_n` must also be joint with `(A_n, X_{n−1})`, for example by independence. | See the repaired proof below |
| 8 | Thm 2(A) upper bound, (89)–(110) | G | The summands of (89) are similarity transforms, which are not Hermitian, so the Lidskii inequality (107) does not apply. Equality (102) "in distribution" reverses the order of the hops, which is invalid when `μ_i` and `α_i` are not i.i.d. | Exact Hermitian identity (`SNRIdentity.lean`), see below |
| 9 | Thm 2(A) lower bound, (95)–(106) | G | The sign of each `±1` in (96) is chosen using the whole trajectory, so the `M_i` are no longer i.i.d. and Fact 3 does not apply. `Ŷ₀` is an eigenvector that depends on `n`, so Theorem 1 (which fixes the initial vector) does not apply. | Proof below avoids Theorem 1 entirely |
| 10 | Thm 2(B) | G | The Taylor expansion of `log(1+x)` about 0 is invalid when `λ_γ=0`. Only convergence in probability is proved, but a.s. is claimed. | `min(x,1)/2 ≤ log(1+x) ≤ x`, applied pathwise (`Capacity.lean: capacity_rate`) |
| 11 | (57), (58), Lemma 5 (61) | T | The factor `n` is missing from the exponents. (61) uses a limit where only `Θ(1)` holds. | `ν = Θ_P(e^{−2nλ_j})`. (61): `nφ̄=Θ(1) ⇔ n/d=Θ(1)` |
| 12 | Lemma 2(A), (43) | G (implicit) | `L(α²μ)` is assumed to exist. Fact 2 also needs `E log⁺‖(αH)⁻¹‖<∞` wherever inverses are used. | State both as assumptions (they hold for Rayleigh fading) |

Checked and found correct: Lemma 3 (all cases), Lemma 4 eq. (52), Lemma 5 eq. (63),
Lemma 6, Lemma 7 (114)/(115), (47)/(48) apart from the `0` term,
`log d−ψ(d) ≥ ψ(d²)−ψ(d)−log d ≥ 0`, (59), (68), and (69).

## Repaired proofs

### Theorem 2(A): corrected proof

Let `F_m = α_mH_m⋯α_1H_1` and `n₀=1`. Then `α_nH_n⋯α_lH_l = F_nF_{l−1}^{-1}`, so

```
R_N = Σ_{m=1}^{n} (F_nF_m^{-1})(F_nF_m^{-1})ᴴ = F_n S_n F_nᴴ,     S_n := Σ_{m=1}^{n} (F_mᴴF_m)^{-1},
R_I = p₀F_nF_nᴴ  ⇒  R_IR_N^{-1} ~ p₀F_nᴴR_N^{-1}F_n = p₀ S_n^{-1}     (exact, pathwise).
```

The Lean proof is `SNRIdentity.lean: snr_identity`. A numerical check with `d=2`,
`n=7` gave matching eigenvalues to 1e‑12.

Hence `E_i(SNR_n) = p₀ / E_{d−i+1}(S_n)`, where `E_k` is the k-th largest eigenvalue.
`S_n` is a sum of positive-definite matrices, so it dominates each of its terms
`T_m = (F_mᴴF_m)^{-1}` in the Loewner order. The eigenvalues of `T_m` are
`σ_k(F_m)^{-2}`.

- **Upper bound.** `E_{d−i+1}(S_n) ≥ max{E_{d−i+1}(T_n), E_{d−i+1}(T_1)} = max{σ_i(F_n)^{-2}, c}`.
  Here `c>0` does not depend on `n`. By Fact 2.4, `limsup (1/n) log E_i(SNR) ≤ min{2λ_i, 0}`.
- **Lower bound.** Let `U_i = {x : limsup (1/m) log‖F_m^{-ᴴ}x‖ ≤ −λ_i}`. This is the
  Oseledets subspace of the cocycle `(α_mH_m)^{-ᴴ}`, whose exponents are `−λ_d > ⋯ > −λ_1`,
  so `dim U_i = i`. Fix a basis of `U_i`. There is a random `K` such that
  `xᴴT_mx = ‖F_m^{-ᴴ}x‖² ≤ K e^{2m(−λ_i+ε)}` for all `m` and every unit `x ∈ U_i`.
  Summing over `m` gives `xᴴS_nx ≤ nK·max{1, e^{2n(−λ_i+ε)}}`. By Courant–Fischer,
  `E_{d−i+1}(S_n) ≤ max_{x∈U_i, ‖x‖=1} xᴴS_nx`. So `liminf (1/n) log E_i(SNR) ≥ min{2λ_i, 0} − 2ε`.

Together these give `lim (1/n) log E_i(R_IR_N^{-1}) = min{0, 2λ_{αH,i}}` almost surely.
Theorem 2(B) follows from `capacity_rate`.

### Theorem 1: corrected proof

Assume `λ_{A,k} > λ_{a,1} > λ_{A,k+1}`; the equality case is the same with one step
merged. For a.e. ω, the Oseledets filtration of `π_n(M)` satisfies
`dim V_i = d+2−i`. Moreover `V_i ∩ {last coordinate = 0} ≅ {y : λ(A,y) ≤ λ_{M,i}}`,
which has dimension `d+1−i` for `i ≤ k+1`. So `V_i ⊄ ker ℓ` and `V_{i+1} ⊊ V_i`, and
`exists_level_one_mem_sdiff` gives `[y;1] ∈ V_i \ V_{i+1}`. Then
`λ(M,[y;1]) = λ_{M,i} = max{λ_{A,i}, λ_{a,1}}`. For `i > k`, take the `i=k+1` vector.

### Lemma 1: corrected proof

Assume:
- `R_n` is i.i.d., independent of `(A_n, X_{n−1})`, symmetric, and `P(R_1=0)=0`;
- `(1/n) log‖X_n‖ → λ` in probability, where `λ` is a constant. (The paper assumes the limit exists.)

Let `Z_n = A_nX_{n−1} − R_n`. Then `Z_n` has the same law as `X_n`, and
`X_n − Z_n = 2R_n`. Suppose `λ<0`. Then
`P(‖X_n‖<e^{nλ/2}) → 1` and `P(‖Z_n‖<e^{nλ/2}) → 1`, so `P(‖R_1‖<e^{nλ/2}) → 1`.
But this probability tends to `P(R_1=0)=0`, a contradiction. Hence `λ ≥ 0`.

## What is formalized (Lean 4 + Mathlib, files in this directory)

| File | Content |
|---|---|
| `Lemma3.lean` | Lemma 3, complete (bounds, both equality cases, the remaining case, (112), (113)) |
| `Harmonic.lean` | Digamma telescoping (55). Lemma 4 (52). Corrected (54) and proof that the original is false. Lemma 5 with explicit `O(1/d²)` error. Scaling consequences (60) and (62) for `d = D(n)`. Corollary 1 counterexample |
| `Capacity.lean` | Theorem 2(B), deterministic core, including the `λ_γ = 0` case |
| `SNRIdentity.lean` | The exact identity `F_nᴴ R_N^{-1} F_n = S_n^{-1}` behind the corrected Theorem 2(A) |
| `AffineLevel.lean` | The linear-algebra core of Theorem 1 (corrected Claims 2–3) |
| `FixedGain.lean` | Telescoping bound behind (114) and (47) |

Not formalized, because Mathlib lacks the probability theory: Oseledets' multiplicative
ergodic theorem (Fact 2), Key's theorem (Fact 3), Forrester's Ginibre Lyapunov spectrum
(used in (42)), and Courant–Fischer for Hermitian eigenvalues. Statements that depend on
them enter the Lean files only as explicit hypotheses (for example the dimension gap in
`theorem1_core`).
