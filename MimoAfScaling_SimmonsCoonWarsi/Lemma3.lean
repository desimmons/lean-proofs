/-
Simmons, Coon, Warsi, "Capacity and Power Scaling Laws for Finite Antenna MIMO
Amplify-and-Forward Relay Networks", arXiv:1508.01773.

Lemma 3 (Lyapunov differences). We write `a = λ_{αH,i}`, `b = λ_{αH,j}` with `i < j`,
so `b < a` (the exponents are distinct, see Lemma 2 / `Harmonic.lean`).

  λ_{γ,i}   = min{0, 2 λ_{αH,i}}                       (Theorem 2)
  φ_{i,j}   = λ_{γ,i} - λ_{γ,j}                         (Definition 5, eq. (50))
  φ̄_{i,j}  = 2 (λ_{αH,i} - λ_{αH,j})                    (eq. (51))

The paper's statement and proof (Appendix E) are correct. This file checks them,
including the three-way case split.
-/
import Mathlib

namespace SCW

/-- `λ_γ = min{0, 2λ}` -/
noncomputable def gam (l : ℝ) : ℝ := min 0 (2 * l)

/-- Lyapunov difference `φ_{i,j}` as a function of `a = λ_i`, `b = λ_j`. -/
noncomputable def phi (a b : ℝ) : ℝ := gam a - gam b

/-- Upper bound `φ̄_{i,j} = 2 (λ_i - λ_j)`. -/
noncomputable def phiBar (a b : ℝ) : ℝ := 2 * (a - b)

/-- Eq. (51), lower bound. -/
theorem phi_nonneg {a b : ℝ} (h : b ≤ a) : 0 ≤ phi a b := by
  simp only [phi, gam, min_def]
  split_ifs <;> linarith

/-- Eq. (51), upper bound (eq. (112) of Appendix E). -/
theorem phi_le_phiBar {a b : ℝ} (h : b ≤ a) : phi a b ≤ phiBar a b := by
  simp only [phi, phiBar, gam, min_def]
  split_ifs <;> linarith

/-- Lemma 3 in full, for distinct exponents `b < a` (that is, `i < j`). -/
theorem lemma3 {a b : ℝ} (hab : b < a) :
    0 ≤ phi a b ∧ phi a b ≤ phiBar a b ∧
    -- lower equality iff `λ_i > λ_j ≥ 0`
    (phi a b = 0 ↔ 0 ≤ b) ∧
    -- upper equality iff `λ_j < λ_i ≤ 0`
    (phi a b = phiBar a b ↔ a ≤ 0) ∧
    -- otherwise (`λ_i > 0 > λ_j`) `φ = -2 λ_j`, strictly between the bounds (eq. (113))
    (0 < a → b < 0 → phi a b = -2 * b ∧ 0 < phi a b ∧ phi a b < phiBar a b) := by
  refine ⟨phi_nonneg hab.le, phi_le_phiBar hab.le, ?_, ?_, ?_⟩
  · simp only [phi, gam, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · simp only [phi, phiBar, gam, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · intro ha hb
    simp only [phi, phiBar, gam, min_def]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

end SCW
