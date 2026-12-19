import OneTurnFlow.CircleFrame

/-! # Smooth convergence to a circle about the original origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


open LengthGrowth.Smoothing

variable (c : ForwardImmersion)

/-- Curves with their original material base points compared with the
same covered circle started in the corresponding phase. -/
def SmoothRoundLimit : Prop :=
  ∀ i : ℕ,TendstoUniformlyOn
    (fun t => iteratedDeriv i (unitCurve (profile c t))-
      iteratedDeriv i (circle (profile c t) (turn c)))
    (fun _ => 0) atTop (Icc 0 1)

theorem smooth_of_excess (hf : c.IsNormalFEF)
    (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    SmoothRoundLimit c := by
  have sn : turn c≠0 := by
    have b : 6 ≤ |turn c| := winding_floor c lim
    exact abs_pos.mp (by linarith only [b])
  obtain ⟨_,pos,tan,_⟩ := round_of_excess c hf lim
  have k : Close (trajectory c).T (standard c).T := by
    simp_rw [deviation_d _ sn] at tan
    exact tan
  intro i
  apply smooth_curve c hf (trajectory c) (standard c) rfl (flat_control (turn c))
    (rotation_limit c hf lim) k (F:=fun t => unitCurve (profile c t))
      (G:=fun t => circle (profile c t) (turn c)) _ _ pos i
  · exact funext fun t => funext fun x => (unit_d _ x).deriv
  exact funext fun t => funext fun x => (circle_d _ _ x sn).deriv

theorem low_energy_smooth (hf : c.IsNormalFEF) (nonzero : turn c≠0)
    {s : ℝ} (hs : 0≤s) (cap : 2*c.normalizedProduct s ≤ 16*π^2) :
    SmoothRoundLimit c := by
  have h := (sharp c hf nonzero hs cap).2.2.2.1.sub_const (c.initialAbsoluteTurning^2)
  rw [sub_self] at h
  exact smooth_of_excess c hf h

theorem nash_smooth (hf : c.IsNormalFEF) {n : ℝ} (hn : 1≤n^2)
    (tr : turn c=2*π*n) {s : ℝ} (hs : 0≤s)
    (small : 2*c.normalizedProduct s ≤ (2*π*n)^2+NashConstants.allowance n) :
    SmoothRoundLimit c :=
  smooth_of_excess c hf (nash_slice c hf hn tr hs small)

end OneTurnFlow

#print axioms OneTurnFlow.low_energy_smooth
#print axioms OneTurnFlow.nash_smooth
#print axioms OneTurnFlow.smooth_of_excess
