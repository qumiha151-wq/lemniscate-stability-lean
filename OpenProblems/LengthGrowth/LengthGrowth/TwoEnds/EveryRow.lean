import LengthGrowth.TwoEnds.SectionRows

/-! # Low rows at all times including the initial slice -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


variable {f g : H} {Y : Fields} {p : ℝ → LowJet} {i : Fin 2}

theorem all_rows (k : ArmRegular l w η Y) (e : Follows Y p) (hl : 1 ≤ l)
    (hw : 0 ≤ w) (ht : 0 ≤ t) : OnArm (lengthAt l w t) (p t) := by
  have q (t : ℝ) := hl.trans (length_min hw l t)
  have u := rows_ae k e q
  refine ⟨fun i => read_every (f := fun t => row (p t) i) (length_cont l w) q (continuous_pi_iff.mp e.1 i.castSucc)
    (row_joint e.1 i) (u.mono fun _ j => j.1 i) ht,?_⟩
  have c : Continuous (fun t => row (p t) 1 (lengthAt l w t)) :=
    (row_joint e.1 1).comp (continuous_id'.prodMk (length_cont l w))
  exact extend_positive c (continuous_const (y := (0:ℝ))) (u.mono fun _ j => j.2) ht

namespace OnArm

theorem sub {b : LowJet} (h : OnArm l d) (k : OnArm l b) (hl : 0 ≤ l) :
    OnArm l (d-b) := by
  refine ⟨fun i => ?_,by rw [row_sub _ _ _ hl,h.2,k.2,sub_zero]⟩
  have m : endMeasure l ≤ half :=
    Measure.restrict_mono (show Ioc 0 l ⊆ Ioi 0 from fun _ h => h.1) le_rfl
  filter_upwards [h.1 i,k.1 i,ae_mono m (Lp.coeFn_sub (d i.castSucc) (b i.castSucc)),
    ae_mono m half_pos] with s u v j hs
  change row (d-b) i s = ((d i.castSucc-b i.castSucc) s).re
  rw [row_sub _ _ _ hs.le,u,v,j,Pi.sub_apply,Complex.sub_re]

theorem size (h : OnArm l d) (i : Fin 2) : endNorm l (row d i) ≤ ‖d‖ :=
  (read_norm _ (h.1 i)).trans (norm_le_pi_norm _ _)

theorem point (h : OnArm l d) (hl : 1 ≤ l) (i : Fin 2) (hs : s ∈ Icc 0 l) :
    |row d i s| ≤ 2 * ‖d‖ := by
  rw [two_mul]
  exact (observe_bound hl (h.1 i) hs).trans
    (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))

theorem diff {b : LowJet} (h : OnArm l d) (k : OnArm l b) (hl : 1 ≤ l)
    (i : Fin 2) (hs : s ∈ Icc 0 l) :
    |row d i s - row b i s| ≤ 2 * ‖d-b‖ := by
  rw [← row_sub _ _ _ hs.1]
  exact (h.sub k (zero_le_one.trans hl)).point hl i hs

end OnArm
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.all_rows
#print axioms LengthGrowth.TwoEnds.Motion.OnArm.diff
