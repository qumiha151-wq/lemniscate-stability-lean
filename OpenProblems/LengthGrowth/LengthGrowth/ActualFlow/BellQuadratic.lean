import LengthGrowth.ActualFlow.BellVars

/-! Pair the two small factors inside each primitive in L². In particular
the quadratic drift estimate has no loss depending on the length. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

private def bellWeight (u : BellVars) : ℝ → ℝ :=
  (fun _ => (3:ℝ))*(u.k*u.k) + (fun _ => (2:ℝ))*(u.k*u.w) +
    (fun _ => (1/2:ℝ))*(u.w*u.w)

private theorem quadratic_eq (u : BellVars) (hv : Continuous u.v)
    (hw : Continuous u.w) (hc : Continuous (bellWeight u * u.w)) :
    u.quadratic = (-u.w)*u.v + u.m *
      (bellPrim u.v u.v + -bellPrim (bellWeight u * u.w) u.w) := by
  funext x
  simp only [BellVars.quadratic,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,bellPrim]
  rw [← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (f := fun y => u.v y * u.v y)
      (g := fun y => bellWeight u y * u.w y * u.w y)
      ((hv.mul hv).intervalIntegrable _ _) ((hc.mul hw).intervalIntegrable _ _)]
  congr 2
  apply intervalIntegral.integral_congr
  intro y _
  simp only [bellWeight,Pi.add_apply,Pi.mul_apply]
  ring

theorem bell_quadratic {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L H Y : ℝ} {u r : BellVars},
      BellControl L H A Y u r → PairSup L H (C * Y^2) u.quadratic r.quadratic := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  let B := 2*3*(2*A*A) + 2*2*(2*A*1) + 2*(1/2:ℝ)*(2*1*1)
  refine ⟨2+2*A*(2+2*(2*B)),by unfold B; positivity,?_⟩
  intro L H Y u r h
  have w := h.w.up h.pos h.small
  have co : PairSup L H B (bellWeight u) (bellWeight r) := by
    have p := (((Twin.number L h.pos 3).times (h.k.times h.k)).plus
      ((Twin.number L h.pos 2).times (h.k.times w))).plus
      ((Twin.number L h.pos (1/2)).times (w.times w))
    rw [abs_of_pos (by norm_num : (0:ℝ) < 3),abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at p
    exact p
  have hw := co.act h.w₂
  rw [quadratic_eq u h.v.left.cont h.w.left.cont hw.left.cont,
      quadratic_eq r h.v.right.cont h.w.right.cont hw.right.cont]
  have d := (h.v₂.primitive h.v₂).plus (hw.primitive h.w₂).flip
  exact (h.w.flip.times h.v |>.plus (h.m.times d)).up h.pos (le_of_eq (by ring))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.bell_quadratic
