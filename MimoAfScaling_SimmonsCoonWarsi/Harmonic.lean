/-
Lemma 4, Lemma 5 and Corollary 1 of arXiv:1508.01773.

By Lemma 2, eq. (42): `λ_{αH,i} = (L + ψ(d-i+1)) / 2`, where `ψ` is the digamma
function. The only fact about `ψ` used is the recurrence (55): `ψ(x+1) = ψ(x) + 1/x`.
So we take `ψ` as any function with that property.

Findings checked here:
* Lemma 4, eq. (52): correct.
* Eq. (54) is WRONG. The sum in (52) has `j - i` terms, not `j - i + 1`. The lower
  bound `(j-i+1)/(d-i) ≤ φ̄_{i,j}` is false: `d = 2, i = 1, j = 2` gives
  `φ̄ = 1 < 2`. The corrected bound is `(j-i)/(d-i) ≤ φ̄ ≤ (j-i)/(d-j+1)`
  (`S_bounds`). The same off-by-one is in eq. (66), which is the case `(1, i)`:
  the exponents there should be `n(i-1)/(d-1)` and `n(i-1)/(d-i+1)`.
* Lemma 5, eq. (63): correct, with an explicit error bound (`S_asymp`). Its scaling
  consequences hold in the form proved in `lemma5_scaling`.
* Corollary 1 as stated ("`λ_i > 0 > λ_j` is possible only when `d = O(1)`") is
  false. For every `d` and `i < j ≤ d`, some value of `L` gives it
  (`corollary1_fails`). What is true is that the window of `L` has width
  `φ̄_{i,j} = Θ(1/d)`.
-/
import Mathlib
import MimoAfScaling_SimmonsCoonWarsi.Lemma3

open Filter Topology

namespace SCW

/-- Telescoping property of any function satisfying the digamma recurrence (55). -/
theorem digamma_telescope (ψ : ℝ → ℝ) (hψ : ∀ x : ℝ, 0 < x → ψ (x + 1) = ψ x + 1 / x)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ψ n - ψ m = ∑ k ∈ Finset.Ico m n, (1 : ℝ) / k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ← ih]
    have hn : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    push_cast
    rw [hψ (n : ℝ) hn]
    ring

/-- Lyapunov exponent `λ_{αH,i}` of eq. (42), with `L = L(α²μ)`. -/
noncomputable def lam (ψ : ℝ → ℝ) (L : ℝ) (d i : ℕ) : ℝ := (L + ψ ((d - i + 1 : ℕ) : ℝ)) / 2

/-- `S d i j = ∑_{k=d-j+1}^{d-i} 1/k = H_{d-i} - H_{d-j}`. -/
noncomputable def S (d i j : ℕ) : ℝ := ∑ k ∈ Finset.Ico (d - j + 1) (d - i + 1), (1 : ℝ) / k

/-- **Lemma 4, eq. (52).** `φ̄_{i,j} = ∑_{k=d-j+1}^{d-i} 1/k`. -/
theorem lemma4 (ψ : ℝ → ℝ) (hψ : ∀ x : ℝ, 0 < x → ψ (x + 1) = ψ x + 1 / x) (L : ℝ)
    {d i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d) :
    phiBar (lam ψ L d i) (lam ψ L d j) = S d i j := by
  have h := digamma_telescope ψ hψ (m := d - j + 1) (n := d - i + 1) (by omega) (by omega)
  simp only [phiBar, lam, S]
  linarith

section Bounds

variable {d i j : ℕ}

lemma S_card (hij : i < j) (hjd : j ≤ d) :
    (Finset.Ico (d - j + 1) (d - i + 1)).card = j - i := by
  rw [Nat.card_Ico]; omega

lemma mem_bounds (hij : i < j) (hjd : j ≤ d) {k : ℕ}
    (hk : k ∈ Finset.Ico (d - j + 1) (d - i + 1)) :
    (d : ℝ) - j + 1 ≤ k ∧ (k : ℝ) ≤ d - i := by
  rw [Finset.mem_Ico] at hk
  have h1 : d + 1 ≤ k + j := by omega
  have h2 : k + i ≤ d := by omega
  have h1' : (d : ℝ) + 1 ≤ k + j := by exact_mod_cast h1
  have h2' : (k : ℝ) + i ≤ d := by exact_mod_cast h2
  constructor <;> linarith

lemma card_cast (hij : i < j) (hjd : j ≤ d) :
    ((Finset.Ico (d - j + 1) (d - i + 1)).card : ℝ) = (j : ℝ) - i := by
  rw [S_card hij hjd, Nat.cast_sub hij.le]

/-- **Corrected eq. (54).** `(j-i)/(d-i) ≤ φ̄_{i,j} ≤ (j-i)/(d-j+1)`. -/
theorem S_bounds (hij : i < j) (hjd : j ≤ d) :
    ((j : ℝ) - i) / ((d : ℝ) - i) ≤ S d i j ∧ S d i j ≤ ((j : ℝ) - i) / ((d : ℝ) - j + 1) := by
  have hjd' : (j : ℝ) ≤ d := by exact_mod_cast hjd
  have hc := card_cast hij hjd
  constructor
  · have h := Finset.card_nsmul_le_sum (Finset.Ico (d - j + 1) (d - i + 1))
      (fun k : ℕ => (1 : ℝ) / k) (1 / ((d : ℝ) - i)) (fun k hk => by
        obtain ⟨h1, h2⟩ := mem_bounds hij hjd hk
        exact one_div_le_one_div_of_le (by linarith) h2)
    rw [nsmul_eq_mul, hc] at h
    unfold S
    calc ((j : ℝ) - i) / ((d : ℝ) - i) = ((j : ℝ) - i) * (1 / ((d : ℝ) - i)) := by ring
      _ ≤ _ := h
  · have h := Finset.sum_le_card_nsmul (Finset.Ico (d - j + 1) (d - i + 1))
      (fun k : ℕ => (1 : ℝ) / k) (1 / ((d : ℝ) - j + 1)) (fun k hk => by
        obtain ⟨h1, h2⟩ := mem_bounds hij hjd hk
        exact one_div_le_one_div_of_le (by linarith) h1)
    rw [nsmul_eq_mul, hc] at h
    unfold S
    calc _ ≤ _ := h
      _ = ((j : ℝ) - i) / ((d : ℝ) - j + 1) := by ring

/-- **Eq. (54) as printed is false**: its lower bound fails at `d = 2, i = 1, j = 2`. -/
theorem paper_eq54_lower_false :
    ¬ (∀ d i j : ℕ, 1 ≤ i → i < j → j ≤ d →
        ((j : ℝ) - i + 1) / ((d : ℝ) - i) ≤ S d i j) := by
  intro h
  have h' := h 2 1 2 (by norm_num) (by norm_num) (by norm_num)
  have e : Finset.Ico (2 - 2 + 1) (2 - 1 + 1) = ({1} : Finset ℕ) := by decide
  rw [S, e, Finset.sum_singleton] at h'
  norm_num at h'

/-- **Lemma 5, eq. (63), with an explicit error term.**
`0 ≤ φ̄_{i,j} - (j-i)/d ≤ (j-i)(j-1) / (d (d-j+1)) = O(1/d²)` for fixed `i < j`. -/
theorem S_asymp (hi : 1 ≤ i) (hij : i < j) (hjd : j ≤ d) :
    0 ≤ S d i j - ((j : ℝ) - i) / d ∧
    S d i j - ((j : ℝ) - i) / d ≤ ((j : ℝ) - i) * ((j : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - j + 1)) := by
  have hjd' : (j : ℝ) ≤ d := by exact_mod_cast hjd
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hd : (0 : ℝ) < d := by linarith
  have hc := card_cast hij hjd
  have key : S d i j - ((j : ℝ) - i) / d =
      ∑ k ∈ Finset.Ico (d - j + 1) (d - i + 1), ((1 : ℝ) / k - 1 / d) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
    unfold S
    ring
  rw [key]
  constructor
  · apply Finset.sum_nonneg
    intro k hk
    obtain ⟨h1, h2⟩ := mem_bounds hij hjd hk
    have hk0 : (0 : ℝ) < k := by linarith
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hk0 (by linarith)
  · have h := Finset.sum_le_card_nsmul (Finset.Ico (d - j + 1) (d - i + 1))
      (fun k : ℕ => (1 : ℝ) / k - 1 / d)
      (((j : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - j + 1))) (fun k hk => by
        obtain ⟨h1, h2⟩ := mem_bounds hij hjd hk
        have hk0 : (0 : ℝ) < k := by linarith
        have hl : (0 : ℝ) < (d : ℝ) - j + 1 := by linarith
        show (1 : ℝ) / k - 1 / d ≤ ((j : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - j + 1))
        have hA : (d : ℝ) - k ≤ (j : ℝ) - 1 := by linarith
        have hAB : ((d : ℝ) - k) * ((d : ℝ) - j + 1) ≤ ((j : ℝ) - 1) * k :=
          mul_le_mul hA h1 hl.le (by linarith)
        rw [div_sub_div _ _ hk0.ne' hd.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hAB hd.le])
    rw [nsmul_eq_mul, hc] at h
    calc _ ≤ _ := h
      _ = ((j : ℝ) - i) * ((j : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - j + 1)) := by ring

end Bounds

/-- Squeeze lemma: if `c₁ x ≤ y ≤ c₂ x` eventually, then `y → 0 ↔ x → 0`
and `y → ∞ ↔ x → ∞`. -/
lemma squeeze_iff {x y : ℕ → ℝ} {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hx : ∀ᶠ n in atTop, 0 ≤ x n)
    (hlo : ∀ᶠ n in atTop, c₁ * x n ≤ y n) (hhi : ∀ᶠ n in atTop, y n ≤ c₂ * x n) :
    (Tendsto y atTop (𝓝 0) ↔ Tendsto x atTop (𝓝 0)) ∧
    (Tendsto y atTop atTop ↔ Tendsto x atTop atTop) := by
  refine ⟨⟨fun hy => ?_, fun hx0 => ?_⟩, ⟨fun hy => ?_, fun hx0 => ?_⟩⟩
  · have hy' : Tendsto (fun n => y n / c₁) atTop (𝓝 0) := by simpa using hy.div_const c₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy' hx ?_
    filter_upwards [hlo] with n hn
    rw [le_div_iff₀ h₁]; linarith
  · have hup : Tendsto (fun n => c₂ * x n) atTop (𝓝 0) := by simpa using hx0.const_mul c₂
    have hlow : Tendsto (fun n => c₁ * x n) atTop (𝓝 0) := by simpa using hx0.const_mul c₁
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup hlo hhi
  · have hy' : Tendsto (fun n => y n / c₂) atTop atTop := hy.atTop_div_const h₂
    refine tendsto_atTop_mono' atTop ?_ hy'
    filter_upwards [hhi] with n hn
    rw [div_le_iff₀ h₂]; linarith
  · exact tendsto_atTop_mono' atTop hlo (hx0.const_mul_atTop h₁)

/-- **Lemma 5, consequences (60) and (62)**, for antenna counts `d = D n` that vary
with the number of hops: `n φ̄_{i,j} → 0 ⇔ n/d → 0` and `n φ̄_{i,j} → ∞ ⇔ n/d → ∞`
(that is, `d = o(n)`). Consequence (61) holds in the form `n φ̄ = Θ(1) ⇔ n/d = Θ(1)`,
which follows from the same two-sided bound `(j-i)·n/d ≤ n φ̄ ≤ (j-i)j·n/d`. -/
theorem lemma5_scaling {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (D : ℕ → ℕ)
    (hD : ∀ᶠ n in atTop, j ≤ D n) :
    (Tendsto (fun n : ℕ => (n : ℝ) * S (D n) i j) atTop (𝓝 0) ↔
        Tendsto (fun n : ℕ => (n : ℝ) / D n) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => (n : ℝ) * S (D n) i j) atTop atTop ↔
        Tendsto (fun n : ℕ => (n : ℝ) / D n) atTop atTop) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hq : (0 : ℝ) < (j : ℝ) - i := by linarith
  have hj : (0 : ℝ) < j := by linarith
  refine squeeze_iff (x := fun n : ℕ => (n : ℝ) / D n)
    (y := fun n : ℕ => (n : ℝ) * S (D n) i j) hq (mul_pos hq hj) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun n => by
      show (0 : ℝ) ≤ (n : ℝ) / D n
      positivity)
  · filter_upwards [hD] with n hn
    show ((j : ℝ) - i) * ((n : ℝ) / D n) ≤ (n : ℝ) * S (D n) i j
    have h := (S_asymp hi hij hn).1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc ((j : ℝ) - i) * ((n : ℝ) / D n) = (n : ℝ) * (((j : ℝ) - i) / D n) := by ring
      _ ≤ (n : ℝ) * S (D n) i j := mul_le_mul_of_nonneg_left (by linarith) hn0
  · filter_upwards [hD] with n hn
    show (n : ℝ) * S (D n) i j ≤ ((j : ℝ) - i) * j * ((n : ℝ) / D n)
    have h := (S_bounds hij hn).2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hjD : (j : ℝ) ≤ D n := by exact_mod_cast hn
    have hDpos : (0 : ℝ) < D n := by linarith
    have h2 : ((j : ℝ) - i) / ((D n : ℝ) - j + 1) ≤ ((j : ℝ) - i) * j / D n := by
      rw [div_le_div_iff₀ (by linarith) hDpos]
      nlinarith [mul_nonneg (mul_nonneg hq.le (by linarith : (0 : ℝ) ≤ (j : ℝ) - 1))
        (by linarith : (0 : ℝ) ≤ (D n : ℝ) - j)]
    calc (n : ℝ) * S (D n) i j ≤ (n : ℝ) * (((j : ℝ) - i) * j / D n) :=
          mul_le_mul_of_nonneg_left (h.trans h2) hn0
      _ = ((j : ℝ) - i) * j * ((n : ℝ) / D n) := by ring

/-- **Corollary 1 as stated is false.** For every `d` and `1 ≤ i < j ≤ d` there is a
gain profile (a value of `L = L(α²μ)`) with `λ_{αH,i} > 0 > λ_{αH,j}`. -/
theorem corollary1_fails (ψ : ℝ → ℝ) (hψ : ∀ x : ℝ, 0 < x → ψ (x + 1) = ψ x + 1 / x)
    {d i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjd : j ≤ d) :
    ∃ L : ℝ, 0 < lam ψ L d i ∧ lam ψ L d j < 0 := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hjd' : (j : ℝ) ≤ d := by exact_mod_cast hjd
  have hS : 0 < S d i j := by
    have h := (S_asymp hi hij hjd).1
    have : 0 < ((j : ℝ) - i) / d := div_pos (by linarith) (by linarith)
    linarith
  have h4 := lemma4 ψ hψ 0 hij.le hjd
  simp only [phiBar, lam] at h4
  refine ⟨-(ψ ((d - i + 1 : ℕ) : ℝ) + ψ ((d - j + 1 : ℕ) : ℝ)) / 2, ?_, ?_⟩ <;>
    simp only [lam] <;> linarith

end SCW
