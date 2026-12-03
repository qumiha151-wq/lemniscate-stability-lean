import Migration.ClockJacobiSlab
import Migration.JacobiTransportCertified

noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
open JacobiTransport
variable {J : Set ℝ}

/-- The kernel-certified upper of every prefix applies to the geometric
launch integral when its actual traces, clocks and spectral bounds realize
the data of the corresponding certified rows. -/
theorem clockedLaunch_prefix (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ) (knot : ℕ→ℝ)
    (slab : ∀i (hi : i<certifiedRows.length),
      ClockSlabGeometry B θ (knot 0) (knot i) (knot (i+1:ℕ)) certifiedRows[i])
    (k : ℕ) (hk : k≤certifiedRows.length) :
    integratedLaunchNorm B θ (knot 0) (knot k)≤cap (finalUpper (certifiedRows.take k) 0) := by
  apply certified_prefix (fun i=>integratedLaunchNorm B θ (knot 0) (knot i))
  · simp [integratedLaunchNorm]
  · exact fun i hi=>(slab i hi).step
  · exact hk

/-- The resulting 454-row upper for the physical terminal norm, integrated
in the launch parameter and measured in dl/(2 pi). -/
theorem clockedLaunch_terminal (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ) (knot : ℕ→ℝ)
    (slab : ∀i (hi : i<certifiedRows.length),
      ClockSlabGeometry B θ (knot 0) (knot i) (knot (i+1:ℕ)) certifiedRows[i]) :
    integratedLaunchNorm B θ (knot 0) (knot 454) ≤ (14408756135625479947076721029757:ℝ)/10^40 := by
  apply certified_terminal (fun i=>integratedLaunchNorm B θ (knot 0) (knot i))
  · simp [integratedLaunchNorm]
  · exact fun i hi=>(slab i hi).step

private theorem remove_excess {x y q d v e f : ℝ} (xq : 0≤x+q) (qp : 0≤q) (ep : 0≤e)
    (step : y≤(x+q)*Real.exp v) (dose : v≤d+f-e) :
    y/Real.exp f≤(x/Real.exp e+q)*Real.exp d := by
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have bound:=step.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr dose) xq)
  have qbound : q/Real.exp e≤q:=div_le_self qp (Real.one_le_exp_iff.mpr ep)
  calc _ ≤ (x+q)*Real.exp (d+f-e) := bound
       _ = (x/Real.exp e+q/Real.exp e)*Real.exp d*Real.exp f := by
         rw [Real.exp_sub,Real.exp_add]
         ring
       _ ≤ _ := mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right (add_le_add le_rfl qbound) (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Optional cumulative excess for a larger spectral multiplier on selected
rows. Each source term is measured in the original dl/(2 pi) norm. -/
theorem clockedLaunch_terminal_with_excess (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ)
    (knot M excess : ℕ→ℝ) (ep : ∀i,0≤excess i)
    (slab : ∀i (hi : i<certifiedRows.length),
      ClockSlabGeometry B θ (knot 0) (knot i) (knot (i+1)) certifiedRows[i] (M i))
    (dose : ∀i (hi : i<certifiedRows.length), certifiedRows[i].dose*M i≤
      certifiedRows[i].dose+excess (i+1)-excess i) :
    integratedLaunchNorm B θ (knot 0) (knot 454) ≤
      ((14408756135625479947076721029757:ℝ)/10^40)*Real.exp (excess 454) := by
  let x:=fun i=>integratedLaunchNorm B θ (knot 0) (knot i)
  have h:=certified_terminal (fun i=>x i/Real.exp (excess i))
    (by simp [x,integratedLaunchNorm]) (by
      intro i hi
      have S:=slab i hi
      have qp : 0≤certifiedRows[i].load:=by unfold Row.load; positivity
      have xp : 0≤x i:=by
        apply intervalIntegral.integral_nonneg S.first_le
        intro r _
        exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact remove_excess (add_nonneg xp qp) qp (ep i) S.step_with_multiplier (dose i hi))
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.clockedLaunch_terminal
