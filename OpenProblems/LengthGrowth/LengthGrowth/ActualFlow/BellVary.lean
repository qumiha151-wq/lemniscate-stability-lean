import LengthGrowth.ActualFlow.BellVars

/-! The linear variation of the tangential drift uses a single
square-root loss in the interval length. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

theorem bell_vary {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L H Y : ℝ} {u r : BellVars},
      BellControl L H A Y u r → PairSup L H (C*(1+Real.sqrt L)*Y) u.vary r.vary := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  let B := A + 2*(2*A*A)*A
  let E := 2*2*(2*A*(2*B))
  have hb : 0 < B := by unfold B; positivity
  have he : 0 < E := by unfold E; positivity
  refine ⟨4*A + E,by positivity,?_⟩
  intro L H Y u r h
  have eq (a : BellVars) : a.vary = (-a.k)*a.v + a.p*a.w +
      -((fun _ => (2:ℝ)) * (a.m * bellPrim (a.q + a.k*a.k*a.k) a.w)) := by
    funext x
    simp only [BellVars.vary,bellPrim,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,
      pow_succ,pow_zero,one_mul,sub_eq_add_neg]
  rw [eq u,eq r]
  have d := (h.k.flip.times h.v).plus (h.p.times h.w)
  have c := (h.q.plus ((h.k.times h.k).times h.k)).norm (zero_le_one.trans h.len)
  have e := ((Twin.number L h.pos 2).times (h.m.times (c.primitive h.w₂))).flip
  refine (d.plus e).up h.pos ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hy := h.nn
  calc
    _ = (4*A + E*Real.sqrt L)*Y := by unfold E B; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hy
      nlinarith only [he,mul_nonneg ha.le (Real.sqrt_nonneg L)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.bell_vary
