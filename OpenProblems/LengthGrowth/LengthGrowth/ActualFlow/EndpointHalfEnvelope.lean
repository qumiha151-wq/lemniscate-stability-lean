import LengthGrowth.ActualFlow.ForwardDissipation

noncomputable section

open scoped BigOperators

namespace LengthGrowth.ActualFlow.ForwardImmersion

variable (c : ForwardImmersion)

/-- One dyadic step pays for a quarter of the initial normalized squared length. -/
theorem dyadic_length_step_cost (hf : c.IsNormalFEF) {s : ℝ} (hs : 0 < s) :
    c.length (2*s)^2 / (2*s) + (3/2 : ℝ)*c.energy (2*s)^2 +
      (c.length s^2/s)/4 ≤ c.length s^2/s + (3/2 : ℝ)*c.energy s^2 := by
  have sec := c.secant_sq_le_energy_drop hf hs.le (show s ≤ 2*s by linarith)
  field_simp [ne_of_gt hs]
  nlinarith [sq_nonneg (2*c.length (2*s)-3*c.length s)]

/-- Uniform finite Hardy sum for the actual dyadic lengths, directly from the PDE. -/
theorem dyadic_length_square_sum (hf : c.IsNormalFEF) (n : ℕ) :
    c.length ((2:ℝ)^n)^2/(2:ℝ)^n + (3/2 : ℝ)*c.energy ((2:ℝ)^n)^2 +
        (∑ k ∈ Finset.range n, c.length ((2:ℝ)^k)^2/(2:ℝ)^k)/4 ≤
      c.length 1^2 + (3/2 : ℝ)*c.energy 1^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := c.dyadic_length_step_cost hf (s := (2:ℝ)^n) (by positivity)
    rw [Finset.sum_range_succ, pow_succ' (2 : ℝ) n]
    linarith

/-- The two dimensionless physical costs differ only by the relative energy factor. -/
theorem endpoint_cost_identity {s u : ℝ} (he : 0 < c.energy s)
    (hr : 0 ≤ c.energy u) :
    (4*c.energy s^2*(u-s)/c.length s^2)*(1-c.energy u/c.energy s) =
       4*((u-s)*(c.energy s^2-c.energy u^2)/c.length s^2)/(1+c.energy u/c.energy s) := by
  by_cases hl : c.length s = 0
  · simp [hl]
  have hsum : c.energy s + c.energy u ≠ 0 := by linarith
  field_simp [ne_of_gt he, hsum, hl]
  ring

end LengthGrowth.ActualFlow.ForwardImmersion

namespace LengthGrowth.EndpointBlock

/-- Lower bound for the missing squared energy in a later physical window. -/
theorem late_window_drop {x y q eps a loss : ℝ} (hq : 0 < q) (ha : 0 < a)
    (he : 0 < eps) (hx : 2*x ≤ q*eps*a) (hy : q*eps*a ≤ y)
    (hcost : (y-x)^2 ≤ (q^2-1)*loss) (hloss : 0 ≤ loss) :
    eps^2*a^2/4 ≤ loss := by
  have hg : 0 ≤ q*eps*a := by positivity
  have hdiff : q*eps*a/2 ≤ y-x := by linarith
  have hc := mul_self_le_mul_self (show 0 ≤ q*eps*a/2 by positivity) hdiff
  have hmain : q^2*(eps^2*a^2/4) ≤ q^2*loss := by nlinarith
  exact le_of_mul_le_mul_left hmain (by positivity : 0 < q^2)

/-- Sum the actual early energy drops after discarding inadmissible starts. -/
theorem early_windows_force_block_loss {ι : Type*} (windows : Finset ι)
    {j a eps N m budget : ℝ} (hj : 0 < j) (ha : 0 < a) (he : 0 < eps)
    (hm : 0 < m) (hscale : N*a^2*j^2 = 1)
    (hcount : N ≤ 8*m*(windows.card:ℝ)) (loss : ι → ℝ)
    (hcost : ∀ i ∈ windows, eps^2*j^6*a^2/2 ≤ loss i)
    (htotal : ∑ i ∈ windows, loss i ≤ budget) :
    eps^2*j^4/(16*m) ≤ budget := by
  have hagg := (Finset.sum_le_sum hcost).trans htotal
  simp only [Finset.sum_const, nsmul_eq_mul] at hagg
  have hstep := mul_le_mul_of_nonneg_right hcount
    (by positivity : 0 ≤ eps^2*j^6*a^2/2)
  have hbudget := mul_le_mul_of_nonneg_left hagg (show 0 ≤ 8*m by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 16*m)).2
  nlinarith [congrArg (fun v : ℝ => v*(eps^2*j^4)) hscale]

end LengthGrowth.EndpointBlock

