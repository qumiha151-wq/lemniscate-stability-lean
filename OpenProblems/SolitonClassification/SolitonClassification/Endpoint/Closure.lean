import SolitonClassification.Endpoint.Integrals

/-! # A priori bounds from the Dirichlet estimate -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

/-- What is needed of the Dirichlet estimate. -/
def Captured := ∀ s ∈ Ioo l r,|C.u s| ≤ C.M*(K a (C.t s)^2/2)

theorem f_near (h : C.Captured) (hs : s ∈ Ioo l r) : |C.f s^2-1| ≤ C.M := by
  have i := h s hs
  have q := C.Kp hs
  rw [C.displacement hs,C.rescale hs,mul_pow,←sub_one_mul,abs_div,abs_mul,
    abs_of_pos (sq_pos_of_pos q),abs_of_pos (two_pos : (0:ℝ)<2)] at i
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos q)
  linarith

theorem f_upper (h : C.Captured) (hs : s ∈ Ioo l r) : C.f s ≤ 1+C.M/2 := by
  linarith [(abs_le.mp (C.f_near h hs)).2,sq_nonneg (C.f s-1)]

theorem cubic (h : C.Captured) (hs : s ∈ Ioo l r) :
    C.k s^3 ≤ ((1+C.M)*(13/3))*(C.k s*sin (C.x s)) := by
  have j := (C.band.K2 (C.rect hs)).2
  have k : C.t s^2=sin (C.x s) := hgt_sq (Ioo_subset_Icc_self (C.xi hs))
  rw [k] at j
  have b : C.k s^2 ≤ (1+C.M)*(13/3*sin (C.x s)) := by
    rw [C.rescale hs,mul_pow]
    apply mul_le_mul _ j (sq_nonneg _) (by linarith [C.mn])
    linarith [(abs_le.mp (C.f_near h hs)).2]
  linarith only [mul_le_mul_of_nonneg_left b (C.kn s hs)]

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem bend_bound (h : C.Captured) : C.bend^2 ≤ 70*(1+C.M) := by
  have f := C.ck
  have g := C.cx
  have c : Continuous (fun s => ((1+C.M)*(13/3))*(C.k s*sin (C.x s))) := by fun_prop
  have q : Continuous (fun s => C.k s^3) := C.ck.pow 3
  have i := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) C.lr.le
    (q.intervalIntegrable _ _) (c.intervalIntegrable _ _) (fun s hs => C.cubic h hs)
  rw [intervalIntegral.integral_const_mul,C.hgt_integral] at i
  have m := C.mn
  have t := C.band.pos
  have j : ω₀*π*(13/3)*(2*ω₀) ≤ 70 := by
    linarith [mul_le_mul C.band.turn.le C.band.ω₀_range.2 t.le (by norm_num)]
  apply C.bend_cauchy.trans
  apply (mul_le_mul_of_nonneg_left i (mul_pos t pi_pos).le).trans
  linarith only [mul_le_mul_of_nonneg_right j (show 0 ≤ 1+C.M by positivity)]

theorem length_bound (h : C.Captured) : (r-l)^2 ≤ 35*(1+C.M) := by
  linarith [C.bend_bound h,C.length_bend]

theorem product_bound (h : C.Captured) : (r-l)*C.bend ≤ 50*(1+C.M) := by
  linarith [sq_nonneg (7*(r-l)-5*C.bend),C.bend_bound h,C.length_bound h,C.mn]

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem scalar (h : C.Captured) :
    C.M^2 ≤ 0.0288*(1+C.M/10)*(1+C.M)*a^2 := by
  have d := sub_nonneg.mpr C.lr.le
  have j := C.cost_bound (fun _ hs => C.f_upper h hs)
  apply C.msq.trans
  apply (mul_le_mul_of_nonneg_left j (by positivity)).trans
  have m := C.mn
  have v : 0 ≤ budget C.M := by unfold budget; positivity
  have b := mul_le_mul_of_nonneg_right (C.product_bound h)
    (show 0 ≤ budget C.M*a^2 by positivity)
  unfold budget at *
  linarith only [b]

theorem close (h : C.Captured) : C.M ≤ 0.2* |a| := by
  have i := C.scalar h
  have m := C.mn
  have v : |a| ≤ 0.5 := by rw [abs_le];constructor <;> linarith [C.band.lo,C.band.hi]
  by_contra! j
  have p : 0 < C.M := lt_of_le_of_lt (by positivity) j
  have x : a^2 < 25*C.M^2 := by
    rw [←sq_abs]
    nlinarith [abs_nonneg a]
  have y : a^2 ≤ 2.5*C.M := by
    rw [←sq_abs]
    nlinarith [abs_nonneg a]
  have z : a^2 ≤ 0.25 := by
    rw [←sq_abs]
    nlinarith [abs_nonneg a]
  linarith only [i,x,mul_le_mul_of_nonneg_right y m,
    mul_le_mul_of_nonneg_right z (sq_nonneg C.M),sq_nonneg C.M]

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem small (h : C.Captured) : C.M ≤ 0.1 := by
  have e : |a| ≤ 1/2 := by rw [abs_le];constructor <;> linarith [C.band.lo,C.band.hi]
  linarith [C.close h]
theorem short (h : C.Captured) : r-l ≤ 6.25 := by
  nlinarith [C.small h,C.length_bound h]

theorem f_close (h : C.Captured) (hs : s ∈ Ioo l r) :
    |C.f s-1| ≤ 0.106* |a| := by
  have i := C.f_near h hs
  have v := C.fpos hs
  have j : 0.9 ≤ C.f s := by
    nlinarith [(abs_le.mp i).1,C.small h]
  rw [show C.f s^2-1=(C.f s-1)*(C.f s+1) by ring,abs_mul,
    abs_of_pos (show 0 < C.f s+1 by positivity)] at i
  linarith [mul_le_mul_of_nonneg_left j (abs_nonneg (C.f s-1)),C.close h,abs_nonneg a]

theorem support_error (h : C.Captured) (hs : s ∈ Ioo l r) :
    |C.error s| ≤ 0.12* |a| := by
  have m : C.f s ≤ 1.05 := by linarith [C.f_upper h hs,C.small h]
  rw [error,show 1-C.f s*(1+r₂ a (C.t s)) = -(C.f s-1)-C.f s*r₂ a (C.t s) by ring]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_of_nonneg (C.fpos hs)]
  linarith [C.f_close h hs,mul_le_mul m (C.rect hs).r₂_bound (abs_nonneg _) (by norm_num),
    abs_nonneg a]

end Arc

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Arc.f_near
#print axioms ClosedSimilarity.Endpoint.Arc.f_upper
#print axioms ClosedSimilarity.Endpoint.Arc.cubic
#print axioms ClosedSimilarity.Endpoint.Arc.bend_bound
#print axioms ClosedSimilarity.Endpoint.Arc.length_bound
#print axioms ClosedSimilarity.Endpoint.Arc.product_bound
#print axioms ClosedSimilarity.Endpoint.Arc.scalar
#print axioms ClosedSimilarity.Endpoint.Arc.close
#print axioms ClosedSimilarity.Endpoint.Arc.short
#print axioms ClosedSimilarity.Endpoint.Arc.f_close
#print axioms ClosedSimilarity.Endpoint.Arc.support_error
