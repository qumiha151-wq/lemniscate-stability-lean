import LengthGrowth.ActualFlow.EndMain
import LengthGrowth.ActualFlow.EndRestore

/-! A single equation for the perturbation, with the history-dependent
length offset evaluated by the map in EndSelect. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def reducedAt (a : Profile) (R : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  let L := lengthAt R a.w t
  mixed L (u t) ∧ ∀ x ∈ Icc 0 L,
    deriv (fun r => u r x) t - referenceOp a L (u t) x =
      scaleSource a L (lengthOffset a R u t) (u t) x

variable {a : Profile} {R D η P t : ℝ} {u v : ℝ → ℝ → ℝ}

theorem EndPath.reduced_iff (h : EndPath a R η P u v) (H : EndReady a R D)
    (ha : Matching.Front a) (hη : 0 < η) (hP : 0 ≤ P)
    (hp : Real.sqrt R * P ≤ endRadius D a.w η) (ht : 0 < t)
    (hc : ContinuousAt (selectedRate a R u) t)
    (hu : ContDiff ℝ 4 (u t))
    (hj : ∀ x ∈ Icc 0 (lengthAt R a.w t), DifferentiableAt ℝ (Function.uncurry u) (t,x)) :
    reducedAt a R u t ↔
      originalAt (actualQuarter a R (lengthOffset a R u))
        (reconstruct a (lengthAt R a.w) (lengthOffset a R u) u) t := by
  let L := lengthAt R a.w
  let b := lengthOffset a R u
  have hb : LengthLaw a R u b := h.select H hη hP hp
  have hi := (hb.velocity H (h.data H hη hP hp)).1
  constructor
  · exact fun hr => hb.restore ha H.speed H.start hi ht hc hu hj hr.1 hr.2
  intro ho
  have hL (r : ℝ) : 1 ≤ L r := le_trans (by norm_num) (H.long r)
  have hs : 1 ≤ L t + b t := by
    have hl : 2 ≤ L t := H.long t
    linarith [(abs_le.mp (hb.small t)).1]
  have hl : HasDerivAt L a.w t := length_deriv R a.w ht
  have hd : DifferentiableAt ℝ b t := (hb.hasDerivAt hi ht hc).differentiableAt
  have hr : ContDiff ℝ 4 (reconstruct a L b u t) := by
    rw [reconstruct,restore_eq]
    exact (contDiff_infty.mp (truncated_smooth a (L t+b t)) 4).add (physical_smooth _ hu)
  have he : pulled a L b (reconstruct a L b u) = u :=
    funext fun r => pulled_restore a L b u (hL r) (hb.small r)
  have hm := (affine_iff ha (hL t) (hb.small t) hs hl hr
    (reconstruct_joint a (hL t) (hb.small t) hl.differentiableAt hd hj)).mpr ho
  rw [he] at hm
  exact hm.2


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.reduced_iff
