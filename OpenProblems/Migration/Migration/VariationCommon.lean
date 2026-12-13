import Migration.VariationSchedule
import Migration.VariationInputs
import Migration.VariationCutoff

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

/-- A common native interval whose physical endpoint is strictly later
than T. Only the parameter is cut off, and it is unchanged near s₀. -/
theorem common_launch {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) period)
    (pg : ∀ s, Function.Periodic (γ s) period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (s₀ : ℝ) {T : ℝ} (ht : 0 < T) :
    ∃ (w : ℝ → ℝ) (H : ℝ) (θ : ℝ → ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ w ∧ w =ᶠ[𝓝 s₀] id ∧ 0 < H ∧ (∀ s, PhasePath H (θ s)) ∧
      (∀ s, θ s 0 = f (w s)) ∧ ∀ s, T < runTime (r (w s)) (θ s) H := by
  have smooth (s : ℝ) : ContDiff ℝ ∞ (f s) :=
    sf.comp ((contDiff_const (c:=s)).prodMk contDiff_id)
  have cl (s : ℝ) : ClosedAngle (r s) (f s) := by
    have c : Continuous (fun x => (r s:ℂ)*direction (f s x)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (smooth s).continuous).mul continuous_const))
    unfold ClosedAngle
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => vel s x)
      (c.intervalIntegrable ..)]
    have edge := pg s 0
    rw [zero_add] at edge
    exact sub_eq_zero.mpr edge
  obtain ⟨H,χ,hH,p,start,reach⟩ := launch_to_time (pf s₀) (smooth s₀) (hr s₀) (cl s₀)
    (show 0 < T + 1 by positivity)
  have pos : 0 < H := lt_of_le_of_ne hH (by
    intro e
    rw [←e,runTime_zero] at reach
    linarith)
  obtain ⟨ε,he,launch⟩ := p.schedule pos (hr s₀) zero_lt_one
  let d := fun s => realData (f s) (pf s) (smooth s)
  have cd : Continuous d := by
    have c := (shifted_initial_smooth sf pf smooth).continuous.comp
      (continuous_id'.prodMk (continuous_const (y:=(0:ℝ))))
    simpa only [Function.comp_def,shiftData_zero] using c
  have eq : p.datum 0 = d s₀ := by
    apply Subtype.ext
    funext n
    change (1+(n:ℝ)^2) • coeff (fun x => (χ 0 x:ℂ)) n =
      (1+(n:ℝ)^2) • coeff (fun x => (f s₀ x:ℂ)) n
    rw [start]
  let J := {s | |r s-r s₀| < ε ∧ ‖d s-p.datum 0‖ < ε}
  have hj : J ∈ 𝓝 s₀ := by
    have a : Continuous (fun s => |r s-r s₀|) := (sr.continuous.sub continuous_const).abs
    have b : Continuous (fun s => ‖d s-p.datum 0‖) := (cd.sub continuous_const).norm
    exact inter_mem (a.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa using he)))
      (b.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa [eq] using he)))
  obtain ⟨w,sw,inside,near⟩ := local_cutoff hj
  have each (s : ℝ) : ∃ ψ, PhasePath H ψ ∧ ψ 0 = f (w s) ∧ T < runTime (r (w s)) ψ H := by
    obtain ⟨ψ,q,init,close⟩ := launch (pf (w s)) (smooth (w s)) (cl (w s)) (hr (w s))
      (inside s).1 (inside s).2
    exact ⟨ψ,q,init,by linarith only [(abs_lt.mp close).1,reach]⟩
  choose θ path init finish using each
  exact ⟨w,H,θ,sw,near,pos,path,init,finish⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.common_launch
