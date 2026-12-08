/-
Lemma 7, eq. (114), and Lemma 2(B), eq. (47), of arXiv:1508.01773 (fixed gain).

With fixed gain `f_j² = p_j / (d μ_j p_{j-1} + d n₀)`, eq. (4), we have for every `n`

  ∑_{j=1}^{n} log(f_j² μ_j) ≤ log(p_n/p_0) − n log d.

Dividing by `n` and letting `n → ∞` gives `L(f²μ) ≤ lim (1/n) log(p_n/p_0) − log d`.
This is the basis of (114) and of the first term in (47). That part of the paper is
correct.

Two other claims of Lemma 2(B) are wrong (checked by hand in README.md):
* The `0` inside `max{…, 0}` in (47)/(48), which comes from (111), needs an extra
  assumption. Take `p_j = p₀ e^{−j}` (allowed by the model). Then
  `(1/n) log(p_n/p_0) = −1 < 0`.
* "Equality only when n₀ = 0" is false. Take `p_j = p₀ e^{cj}` with `c > 0`. The
  per-hop loss `log(1 + n₀/(μ p_{j-1}))` tends to 0, so its Cesàro mean does too,
  and equality holds in the limit even with `n₀ > 0`.
-/
import Mathlib

namespace SCW

theorem fixed_gain_telescope (d : ℕ) (hd : 0 < d) (p μ : ℕ → ℝ) (n0 : ℝ)
    (hp : ∀ j, 0 < p j) (hμ : ∀ j, 0 < μ j) (hn0 : 0 ≤ n0) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.log (p (j + 1) * μ (j + 1) / (d * μ (j + 1) * p j + d * n0))
      ≤ Real.log (p n / p 0) - n * Real.log d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ j, Real.log (p (j + 1) * μ (j + 1) / (d * μ (j + 1) * p j + d * n0))
      ≤ (Real.log (p (j + 1)) - Real.log (p j)) - Real.log d := by
    intro j
    have hden : 0 < (d : ℝ) * μ (j + 1) * p j + d * n0 :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos hd' (hμ _)) (hp j)) (mul_nonneg hd'.le hn0)
    have hdp : 0 < (d : ℝ) * p j := mul_pos hd' (hp j)
    have h1 : 0 < p (j + 1) * μ (j + 1) / (d * μ (j + 1) * p j + d * n0) :=
      div_pos (mul_pos (hp _) (hμ _)) hden
    have h2 : p (j + 1) * μ (j + 1) / (d * μ (j + 1) * p j + d * n0) ≤ p (j + 1) / (d * p j) := by
      rw [div_le_div_iff₀ hden hdp]
      nlinarith [mul_nonneg (mul_nonneg (hp (j + 1)).le hd'.le) hn0]
    calc _ ≤ Real.log (p (j + 1) / (d * p j)) := Real.log_le_log h1 h2
      _ = _ := by
        rw [Real.log_div (hp (j + 1)).ne' hdp.ne', Real.log_mul hd'.ne' (hp j).ne']
        ring
  calc _ ≤ ∑ j ∈ Finset.range n, ((Real.log (p (j + 1)) - Real.log (p j)) - Real.log d) :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => Real.log (p j)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Real.log_div (hp n).ne' (hp 0).ne']

end SCW
