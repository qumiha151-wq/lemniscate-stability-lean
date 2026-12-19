import OneTurnFlow.Slice
import LengthGrowth.Smoothing.FrenetLimit

/-! # The normalized Frenet pair and the constant-curvature comparison -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


open LengthGrowth.Smoothing

def flat (S : ℝ) : Family where
  f _ i _ := if i=0 then S else 0
  d t i x := by
    simp only [Nat.succ_ne_zero,if_false]
    exact hasDerivAt_const x _
  ends _ _ := rfl

theorem flat_control (S : ℝ) : (flat S).Controlled := by
  intro i
  exact ⟨(flat S).energy i 0,Eventually.of_forall (fun _ => le_rfl)⟩

variable (c : ForwardImmersion)

theorem slice_K (t x : ℝ) :
    (Family.ofCurve c).f t 0 x=unitK (profile c t) x := by
  let g := Smoothing.slice c t
  change g.length^(0+1)*curvature g.position (g.arclengthInverse (g.length*x))=
    unitK g.closedFrenetCurve x
  rw [unitK,g.closedFrenetCurve_curvature,g.closedFrenetCurve_period,pow_one]

def trajectory : Frame where
  k := Family.ofCurve c
  T t := unitT (profile c t)
  norm t x := unitT_norm _ x
  turn t x := by rw [slice_K];exact unitT_d _ x

def standard : Frame where
  k := flat (turn c)
  T t := circleT (profile c t) (turn c)
  norm t x := circleT_norm (profile c t) _ x
  turn t x := circleT_d (profile c t) _ x

theorem rotation_error (hf : c.IsNormalFEF) {t : ℝ} (ht : 0≤t) :
    ((trajectory c).k.diff (standard c).k).energy 0 t=c.multicoverOscillation t := by
  rw [←profile_excess c ht,←scaled_error _ _ (profile_turn c hf ht)]
  apply intervalIntegral.integral_congr
  intro x _
  change ((Family.ofCurve c).f t 0 x-turn c)^2=(turn c-unitK (profile c t) x)^2
  rw [slice_K];ring

theorem rotation_limit (hf : c.IsNormalFEF)
    (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    Tendsto (((trajectory c).k.diff (standard c).k).energy 0) atTop (𝓝 0) := by
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using (rotation_error c hf ht).symm

end OneTurnFlow

#print axioms OneTurnFlow.rotation_error
#print axioms OneTurnFlow.rotation_limit
