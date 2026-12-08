/-
Theorem 2, second statement (B) of arXiv:1508.01773: from the SNR exponent to the
capacity exponent.

If the eigenchannel SNR `x_n = E_i(R_I R_N⁻¹)` satisfies `(1/n) log x_n → λ_γ ≤ 0`,
then `c_{n,i} = log(1 + x_n)` satisfies `(1/n) log c_{n,i} → λ_γ`.

The paper's proof (end of Appendix C) uses a Taylor expansion of `log(1+x)` about
`x = 0`. That is not valid when `λ_γ = 0`, because then `x_n` need not tend to 0.
It also proves only convergence in probability, while the statement claims almost
sure convergence. The proof below uses the two-sided bound
`min(x,1)/2 ≤ x/(1+x) ≤ log(1+x) ≤ x`. It is deterministic, so it applies to each
sample path and gives almost sure convergence.
-/
import Mathlib

open Filter Topology

namespace SCW

lemma loglog_upper {x : ℝ} (hx : 0 < x) : Real.log (Real.log (1 + x)) ≤ Real.log x := by
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
    linarith
  exact Real.log_le_log (Real.log_pos (by linarith)) h1

lemma loglog_lower {x : ℝ} (hx : 0 < x) :
    min (Real.log x) 0 - Real.log 2 ≤ Real.log (Real.log (1 + x)) := by
  have hne : (1 + x) ≠ 0 := by positivity
  have h1 : x / (1 + x) ≤ Real.log (1 + x) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + x)
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp <;> ring
    linarith
  rcases le_total x 1 with hx1 | hx1
  · have h2 : x / 2 ≤ Real.log (1 + x) := by
      have : x / 2 ≤ x / (1 + x) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      linarith
    have h3 : Real.log (x / 2) ≤ Real.log (Real.log (1 + x)) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_div hx.ne' (by norm_num)] at h3
    have : min (Real.log x) 0 ≤ Real.log x := min_le_left _ _
    linarith
  · have h2 : 1 / 2 ≤ Real.log (1 + x) := by
      have : (1 : ℝ) / 2 ≤ x / (1 + x) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      linarith
    have h3 : Real.log (1 / 2) ≤ Real.log (Real.log (1 + x)) :=
      Real.log_le_log (by norm_num) h2
    rw [one_div, Real.log_inv] at h3
    have : min (Real.log x) 0 ≤ 0 := min_le_right _ _
    linarith

/-- **Theorem 2 (B), deterministic core.** -/
theorem capacity_rate {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) {L : ℝ} (hL : L ≤ 0)
    (h : Tendsto (fun n : ℕ => Real.log (x n) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log (Real.log (1 + x n)) / n) atTop (𝓝 L) := by
  have hup : ∀ n : ℕ, Real.log (Real.log (1 + x n)) / n ≤ Real.log (x n) / n := fun n =>
    div_le_div_of_nonneg_right (loglog_upper (hx n)) (Nat.cast_nonneg n)
  have hlo : ∀ n : ℕ, (min (Real.log (x n)) 0 - Real.log 2) / n ≤
      Real.log (Real.log (1 + x n)) / n := fun n =>
    div_le_div_of_nonneg_right (loglog_lower (hx n)) (Nat.cast_nonneg n)
  have hlim : Tendsto (fun n : ℕ => (min (Real.log (x n)) 0 - Real.log 2) / n) atTop (𝓝 L) := by
    have e : (fun n : ℕ => min (Real.log (x n) / n) 0 - Real.log 2 / n) =ᶠ[atTop]
        (fun n : ℕ => (min (Real.log (x n)) 0 - Real.log 2) / n) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      show min (Real.log (x n) / n) 0 - Real.log 2 / n = (min (Real.log (x n)) 0 - Real.log 2) / n
      rw [sub_div, ← min_div_div_right hn'.le, zero_div]
    have h2 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h3 : Tendsto (fun n : ℕ => min (Real.log (x n) / n) 0 - Real.log 2 / n) atTop
        (𝓝 (min L 0 - 0)) := (h.min tendsto_const_nhds).sub h2
    rw [min_eq_left hL, sub_zero] at h3
    exact h3.congr' e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim h hlo hup

end SCW
