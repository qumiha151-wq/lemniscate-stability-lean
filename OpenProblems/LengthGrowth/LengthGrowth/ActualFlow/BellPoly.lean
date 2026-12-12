import LengthGrowth.ActualFlow.BellVars

/-! Estimate the local curvature polynomial on two slices. Every term
contains a product of two perturbations. When the second derivative
occurs, it is the factor estimated in L². -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private theorem poly_expand (u : BellVars) :
    u.poly =
      (fun _ : ℝ => -(5/2 : ℝ)) *
        (u.q * (u.w*u.w) + ((fun _ : ℝ => (2:ℝ))*u.k + u.w) * (u.w*u.z)) +
      (fun _ : ℝ => (-3:ℝ)) *
        ((fun _ : ℝ => (2:ℝ))*u.p * (u.w*u.v) + (u.k+u.w)*(u.v*u.v)) +
      (fun _ : ℝ => -(1/2 : ℝ)) *
        (((fun _ : ℝ => (10:ℝ))*u.k*u.k*(u.k+u.w) +
          ((fun _ : ℝ => (5:ℝ))*u.k + u.w)*(u.w*u.w)) * (u.w*u.w)) := by
  funext x
  simp only [BellVars.poly,localQuadratic,Pi.mul_apply,Pi.add_apply]
  ring

theorem bell_poly {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L H Y : ℝ} {u r : BellVars}, BellControl L H A Y u r →
      PairSq L H (C * Y^2) u.poly r.poly := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  refine ⟨44*(5*A+1) + 320*A^2*(A+1) + 16*(10*A+1),by positivity,?_⟩
  intro L H Y u r h
  have w := h.w.up h.pos h.small
  have ww := h.w.act h.w₂
  have n := Twin.number L h.pos
  have a := (n (-(5/2))).act ((h.q.act ww).plus₂
    ((((n 2).times h.k).plus w).act (h.w.act h.z)))
  have b := (n (-3)).act ((((n 2).times h.p).act (h.w.act h.v₂)).plus₂
    ((h.k.plus w).act (h.v.act h.v₂)))
  have p := ((((n 10).times h.k).times h.k).times (h.k.plus w)).plus
    ((((n 5).times h.k).plus w).times (w.times w))
  have c := (n (-(1/2))).act (p.act ww)
  rw [poly_expand,poly_expand]
  apply ((a.plus₂ b).plus₂ c).up₂ h.pos
  apply le_of_eq
  norm_num
  ring

#print axioms bell_poly

end LengthGrowth.RotatingFront.Rows.Join
