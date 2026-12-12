import LengthGrowth.ActualFlow.ScaleBoundary
import LengthGrowth.ActualFlow.ScaleEvolution
import LengthGrowth.ActualFlow.ScaleEndpoint
import LengthGrowth.ActualFlow.LoopMain

/-! Exact equivalence on classical slices. Neither side requires a
choice of length velocity in advance. The initial trace is unchanged. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def originalAt (l : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt l (-G (k t) (l t)) t ∧ mixed (l t) (k t) ∧
  ∀ s ∈ Icc 0 (l t), deriv (fun r => k r s) t = B (k t) s

def affineAt (a : Profile) (L b : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt b (lengthRate a (L t) (b t) (v t)) t ∧ mixed (L t) (v t) ∧
  ∀ x ∈ Icc 0 (L t), deriv (fun r => v r x) t - referenceOp a (L t) (v t) x =
    scaleSource a (L t) (b t) (v t) x

variable {a : Profile} {L b : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {t : ℝ}

theorem affine_iff (h : Matching.Front a) (hL : 1 ≤ L t)
    (hb : |b t| ≤ 1/2) (hs : 1 ≤ L t + b t) (hl : HasDerivAt L a.w t)
    (hv : ContDiff ℝ 4 (k t))
    (hk : ∀ s ∈ Icc 0 (L t+b t), DifferentiableAt ℝ (Function.uncurry k) (t,s)) :
    affineAt a L b (pulled a L b k) t ↔ originalAt (fun r => L r + b r) k t := by
  have ht : ContDiff ℝ 4 (truncated a (L t+b t)) :=
    contDiff_infty.mp (truncated_smooth a (L t+b t)) 4
  have hv' : ContDiff ℝ 4 (pulled a L b k t) :=
    (hv.sub ht).comp (contDiff_const.mul contDiff_id)
  have dm := restore_mixed h hL hb hs hv'
  rw [restore_pulled a L b k hL hb] at dm
  unfold affineAt originalAt
  rw [length_equation a hL hb hl k]
  refine and_congr_right fun he => ?_
  rw [dm]
  refine and_congr_right fun hm => ?_
  refine Iff.trans ?_ (stretch_range hL hb (P := fun s => deriv (fun r => k r s) t = B (k t) s))
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have e := scale_residual h hL hb hs hl he hv' hm.1 x (hk _ (stretch_maps hL hb hx))
  exact (sub_eq_zero.symm.trans ((congrArg (fun z : ℝ => z = 0) e).to_iff)).trans sub_eq_zero

theorem affine_form {R : ℝ} (h : Matching.Front a) (hL : L t = lengthAt R a.w t)
    (v : ℝ → ℝ → ℝ) :
    affineAt a L b v t ↔
    HasDerivAt b (lengthRate a (L t) (b t) (v t)) t ∧ mixed (L t) (v t) ∧
    ∀ x ∈ Icc 0 (L t),
      (form a R t (embeddedJet (v t)) (fun x => ↑(deriv (fun r => v r x) t)) x).re =
        scaleSource a (L t) (b t) (v t) x := by
  unfold affineAt
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [form_reference h R t (v t) (fun y => deriv (fun r => v r y) t) hx.1,← hL]

theorem length_first (a : Profile) {r c : ℝ} (hr : 1 ≤ r) (hc : |c| ≤ 1/2) (hs : 1 ≤ r+c)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (he : deriv v r = 0) :
    let m := stretch r c
    let U := truncated a (r+c)
    lengthRate a r c v = -G U (r+c) - a.w -
      ∫ x in (0:ℝ)..r, endpointTerm m (U (m*x)) (deriv U (m*x)) (v x) (deriv v x) := by
  have hm : 1 ≤ stretch r c*r := by rwa [stretch_mul hr c]
  have p := velocity_endpoint a (stretch_pos hr hc) hm hv he
  rw [stretch_mul hr c] at p
  dsimp only [lengthRate,driftEnd]
  rw [restore_eq]
  unfold physical
  rw [p]
  ring

theorem restore_zero_length (a : Profile) (R : ℝ) (v : ℝ → ℝ) :
    restore a R 0 v = truncated a R + v := by
  rw [restore_eq]
  funext s
  simp [stretch,physical]


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.affine_iff
#print axioms LengthGrowth.RotatingFront.Rows.Join.affine_form
#print axioms LengthGrowth.RotatingFront.Rows.Join.length_first
