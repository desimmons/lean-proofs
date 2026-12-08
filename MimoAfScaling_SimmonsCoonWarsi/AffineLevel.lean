/-
Theorem 1 (Appendix A) of arXiv:1508.01773: the linear-algebra core of Claims 1–3.

Setting: `E = ℂ^{d+1}`, `ℓ` = last coordinate, `Y = {ℓ = 1}`, and `V_1 ⊋ V_2 ⊋ ⋯` is
the Oseledets filtration of `π_n(M)` (Fact 2.3), which depends on the sample
path ω. Theorem 1 needs, for each `i ≤ k+1`, a point of `(V_i \ V_{i+1}) ∩ Y`.

Problems with the paper's proof of Claim 3:
* (76) is called "clear", but the direction `(V_i \ V_{i+1}) ∩ Y = ∅ ⇒ V_i ∩ Y = ∅`
  (when `Y ⊄ V_{i+1}`) is exactly the nontrivial step. `exists_level_one_mem_sdiff`
  below proves it.
* (80) asserts "Y contains the d-dimensional subspace A = {[y;0]}". That is false:
  `Y ∩ A = ∅`.
* Claim 3 (1) covers only `i ≤ k`, but Claim 2 also needs `i = k+1`, which gives the
  exponent `λ_{a,1}`.
* The vector `X₀` that the proof builds depends on ω (as does the filtration). For
  i.i.d. Gaussian `A_i` and a *deterministic* `X₀`, the exponent is `λ_{A,1}` almost
  surely (Furstenberg–Kifer). So "∃ X₀ ∈ ℂ^d" must be read as "for a.e. ω there is
  an `X₀(ω)`".

Corrected argument. For `i ≤ k+1`: `dim V_i = d+2-i` and
`V_i ∩ ker ℓ ≅ {y : λ(A,y) ≤ λ_{M,i}}`, which has dimension `d+1-i`. So `V_i ⊄ ker ℓ`
(`not_le_ker_of_finrank`), and `exists_level_one_mem_sdiff` gives the point.
-/
import Mathlib

namespace SCW

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- If `W < V` and `V` is not contained in `ker ℓ`, then some `y ∈ V \ W` has `ℓ y = 1`. -/
theorem exists_level_one_mem_sdiff (ℓ : E →ₗ[K] K) {V W : Submodule K E}
    (hWV : W < V) (hV : ¬ V ≤ LinearMap.ker ℓ) :
    ∃ y ∈ V, y ∉ W ∧ ℓ y = 1 := by
  obtain ⟨v, hvV, hv⟩ : ∃ v ∈ V, ℓ v ≠ 0 := by
    by_contra h
    exact hV (fun x hx => LinearMap.mem_ker.mpr (by
      by_contra hx'
      exact h ⟨x, hx, hx'⟩))
  obtain ⟨u, huV, huW⟩ := exists_mem_notMem_of_lt hWV
  have hv0V : (ℓ v)⁻¹ • v ∈ V := V.smul_mem _ hvV
  have hlv0 : ℓ ((ℓ v)⁻¹ • v) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  by_cases h0 : (ℓ v)⁻¹ • v ∈ W
  · refine ⟨u + (1 - ℓ u) • ((ℓ v)⁻¹ • v), V.add_mem huV (V.smul_mem _ hv0V), ?_, ?_⟩
    · intro hmem
      apply huW
      have e : u = (u + (1 - ℓ u) • ((ℓ v)⁻¹ • v)) - (1 - ℓ u) • ((ℓ v)⁻¹ • v) := by abel
      rw [e]
      exact W.sub_mem hmem (W.smul_mem _ h0)
    · rw [map_add, map_smul, smul_eq_mul, hlv0]
      ring
  · exact ⟨(ℓ v)⁻¹ • v, hv0V, h0, hlv0⟩

/-- A dimension gap rules out `V ≤ ker ℓ`. -/
theorem not_le_ker_of_finrank (ℓ : E →ₗ[K] K) {V : Submodule K E}
    (h : Module.finrank K ↥(V ⊓ LinearMap.ker ℓ) < Module.finrank K V) :
    ¬ V ≤ LinearMap.ker ℓ := by
  intro hle
  rw [inf_eq_left.mpr hle] at h
  exact lt_irrefl _ h

/-- **Theorem 1, corrected core (Claim 2 for all `i ≤ k+1`).** The inputs from the
multiplicative ergodic theorem are the strict inclusion of the filtration and the
dimension gap `dim (V_i ∩ ker ℓ) = d+1-i < d+2-i = dim V_i`. -/
theorem theorem1_core (ℓ : E →ₗ[K] K) (V : ℕ → Submodule K E) (i : ℕ)
    (hlt : V (i + 1) < V i)
    (hdim : Module.finrank K ↥(V i ⊓ LinearMap.ker ℓ) < Module.finrank K (V i)) :
    ∃ y ∈ V i, y ∉ V (i + 1) ∧ ℓ y = 1 :=
  exists_level_one_mem_sdiff ℓ hlt (not_le_ker_of_finrank ℓ hdim)

end SCW
