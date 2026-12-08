/-
Theorem 2, first statement (A) of arXiv:1508.01773: the exact matrix identity behind
a corrected proof.

Set `F m := α_m H_m ⋯ α_1 H_1 = π_m(αH)`. Then `α_n H_n ⋯ α_l H_l = F n (F (l-1))⁻¹`,
and with `n₀ = 1` (as the paper also assumes in Appendix C) eq. (17) reads

  R_N = I + ∑_{l=2}^{n} (F n (F (l-1))⁻¹)(F n (F (l-1))⁻¹)ᴴ
      = ∑_{m=1}^{n} (F n (F m)⁻¹)(F n (F m)⁻¹)ᴴ        (the m = n term is I).

Also `R_I = p₀ F n (F n)ᴴ`. Since `R_I R_N⁻¹` is similar to `p₀ (F n)ᴴ R_N⁻¹ F n`,
the identity below gives, exactly and for every sample path,

  eig(R_I R_N⁻¹) = p₀ · eig(S_n⁻¹),   S_n := ∑_{m=1}^{n} (F m)⁻¹ ((F m)⁻¹)ᴴ,

a Hermitian positive-definite sum. The paper's eqs. (89)–(104) try to reach this form,
but (89) is a sum of non-Hermitian similarity transforms. Applying the Hermitian
Lidskii inequality (107) to it, and the "in distribution" step (102), are not
justified. The sign-selection trick in (96)–(99), and the use of an initial vector
that depends on `n` in Theorem 1, are not justified either. With the identity below,
Theorem 2(A) follows from Loewner monotonicity and Courant–Fischer. See README.md.
-/
import Mathlib

open Matrix

namespace SCW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Pᴴ (P S Pᴴ)⁻¹ P = S⁻¹` for invertible `P`. -/
theorem congr_inv {P S : Matrix ι ι ℂ} (hP : IsUnit P.det) :
    Pᴴ * (P * S * Pᴴ)⁻¹ * P = S⁻¹ := by
  have hPH : IsUnit Pᴴ.det := by rw [det_conjTranspose]; exact hP.star
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [← mul_assoc, Matrix.mul_nonsing_inv _ hPH, one_mul]
  rw [mul_assoc, Matrix.nonsing_inv_mul _ hP, mul_one]

/-- Factorisation of the noise covariance: `R_N = F n · S_n · (F n)ᴴ`. -/
theorem noise_factor (n : ℕ) (F : ℕ → Matrix ι ι ℂ) :
    ∑ m ∈ Finset.Icc 1 n, (F n * (F m)⁻¹) * (F n * (F m)⁻¹)ᴴ
      = F n * (∑ m ∈ Finset.Icc 1 n, (F m)⁻¹ * ((F m)⁻¹)ᴴ) * (F n)ᴴ := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [conjTranspose_mul]
  simp only [mul_assoc]

/-- **Key identity for Theorem 2(A):** `(F n)ᴴ R_N⁻¹ (F n) = S_n⁻¹`. -/
theorem snr_identity (n : ℕ) (F : ℕ → Matrix ι ι ℂ) (hF : IsUnit (F n).det) :
    (F n)ᴴ * (∑ m ∈ Finset.Icc 1 n, (F n * (F m)⁻¹) * (F n * (F m)⁻¹)ᴴ)⁻¹ * F n
      = (∑ m ∈ Finset.Icc 1 n, (F m)⁻¹ * ((F m)⁻¹)ᴴ)⁻¹ := by
  rw [noise_factor]
  exact congr_inv hF

end SCW
