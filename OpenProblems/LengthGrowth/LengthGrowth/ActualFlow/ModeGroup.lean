import LengthGrowth.ActualFlow.ModeRecovery
import LengthGrowth.ActualFlow.ModeSeries
import LengthGrowth.ActualFlow.ModeShell

/-! Differentiate the slope by first grouping its absolutely convergent
series into frequency shells. The derivative estimate uses only a
summable majorant for the shells. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem mode_group_hasSum {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n : ℕ => ∑ i ∈ modeShell (2^n), f i) (∑' i, f i) := by
  let band := fun i => (unique_modeShell i).exists.choose
  have hb (i : ℕ) : i ∈ modeShell (2^(band i)) := (unique_modeShell i).exists.choose_spec
  refine (hf.hasSum.tsum_fiberwise band).congr_fun ?_
  intro n
  have he : band ⁻¹' {n} = (modeShell (2^n) : Set ℕ) := by
    ext i
    change band i = n ↔ i ∈ modeShell (2^n)
    exact ⟨fun h => h ▸ hb i,fun h => (unique_modeShell i).unique (hb i) h⟩
  rw [he,Finset.tsum_subtype']

variable {c : ℕ → ℝ}

private def cosBlock (c : ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  ∑ i ∈ modeShell (2^n), 2*(mode_freq i*c i)*Real.cos (mode_freq i*z)

private def diffBlock (c : ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  ∑ i ∈ modeShell (2^n), -2*(mode_freq i^2*c i)*Real.sin (mode_freq i*z)

private theorem cosBlock_sum (h₁ : Summable (fun i => |mode_freq i*c i|)) (z : ℝ) :
    HasSum (fun n => cosBlock c n z) (modeCosSeries c z) := by
  apply mode_group_hasSum (f := fun i => 2*(mode_freq i*c i)*Real.cos (mode_freq i*z))
  apply Summable.of_norm_bounded (h₁.mul_left 2)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private theorem cosBlock_deriv (c : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (cosBlock c n) (diffBlock c n z) z := by
  unfold cosBlock diffBlock
  refine HasDerivAt.fun_sum (A := fun i x => 2*(mode_freq i*c i)*Real.cos (mode_freq i*x))
    (A' := fun i => -2*(mode_freq i^2*c i)*Real.sin (mode_freq i*z)) ?_
  intro i _
  apply (((hasDerivAt_id' z).const_mul (mode_freq i)).cos.const_mul
    (2*(mode_freq i*c i))).congr_deriv
  ring

private theorem diffBlock_bound (c : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    ‖diffBlock c n z‖ ≤ 2 * ∑ i ∈ modeShell (2^n), |mode_freq i^2*c i| := by
  rw [Real.norm_eq_abs,diffBlock,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem mode_group_deriv (h₁ : Summable (fun i => |mode_freq i*c i|))
    (hc : Summable (fun n : ℕ => ∑ i ∈ modeShell (2^n), |mode_freq i^2*c i|)) (z : ℝ) :
    HasDerivAt (modeCosSeries c)
      (∑' n : ℕ, ∑ i ∈ modeShell (2^n), -2*(mode_freq i^2*c i)*Real.sin (mode_freq i*z)) z := by
  have he : modeCosSeries c = fun y => ∑' n, cosBlock c n y :=
    funext fun y => (cosBlock_sum h₁ y).tsum_eq.symm
  rw [he]
  exact hasDerivAt_tsum (hc.mul_left 2) (cosBlock_deriv c) (diffBlock_bound c)
    (cosBlock_sum h₁ 0).summable z

theorem mode_group_deriv_cont
    (hc : Summable (fun n : ℕ => ∑ i ∈ modeShell (2^n), |mode_freq i^2*c i|)) :
    Continuous (fun z => ∑' n : ℕ, ∑ i ∈ modeShell (2^n),
      -2*(mode_freq i^2*c i)*Real.sin (mode_freq i*z)) :=
  continuous_tsum (f := diffBlock c) (by intro n; unfold diffBlock; fun_prop)
    (hc.mul_left 2) (diffBlock_bound c)

#print axioms mode_group_hasSum
#print axioms mode_group_deriv
#print axioms mode_group_deriv_cont

end LengthGrowth.RotatingFront.Rows.Join
