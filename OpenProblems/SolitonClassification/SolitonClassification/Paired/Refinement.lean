import SolitonClassification.Paired.Projection

/-! # A second test function and a sharper estimate -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

def testGain (s : ℝ) := 2*ω₀/5*C.t s^3*cos (C.x s)

theorem dtestGain (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt C.testGain (C.k s*C.t s*((1-C.t s^4)-0.4)) s := by
  have i : HasDerivAt C.t (C.k s/ω₀*cos (C.x s)/(2*C.t s)) s :=
    hgt_der (C.xi hs) (C.dx s)
  apply (((i.pow 3).const_mul (2*ω₀/5)).mul (C.dx s).cos).congr_deriv
  have u : 0 < C.t s := hgt_pos (C.xi hs)
  have w := C.band.pos
  simp only [Pi.pow_apply,←C.height hs]
  norm_num
  field_simp
  linear_combination 3*C.k s*(C.circle hs)

theorem cGain : Continuous C.testGain := by
  have i := C.ct
  have j := C.cx
  unfold testGain
  fun_prop

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem peak_limit (m : C.M ≤ 1/2) (hs : s ∈ Ioo C.l C.r) :
    C.k s ≤ 1.30*R a*C.t s := by
  have i := C.rect hs
  obtain ⟨_,v⟩ := ratio_first (C.fpos hs) (C.f_near C.captured hs) m
  rw [C.rescale hs,K]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul v i.y_range.2 i.yp.le (by norm_num))
    (mul_nonneg C.band.rp.le i.zero)]

theorem gain_point (m : C.M ≤ 1/2) (hs : s ∈ Ioo C.l C.r) :
    C.k s^2-(C.k s*C.t s^2)^2-0.4*(1.30*R a)^2*C.t s^2 ≤
    (1.30*R a)*(C.k s*C.t s*((1-C.t s^4)-0.4)) := by
  have j := C.peak_limit m hs
  have w : 0 ≤ 1-C.t s^4 := by rw [←C.circle hs]; positivity
  linarith only [mul_le_mul_of_nonneg_right j (mul_nonneg (C.kn s hs) w),
    mul_le_mul_of_nonneg_right j ((C.kn s hs).trans j)]

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem gain_bound (m : C.M ≤ 1/2) : C.gain ≤ 0.4*(1.30*R a)^2*C.vol := by
  have i : Continuous (fun s => C.k s^2) := C.ck.pow _
  have j : Continuous (fun s => (C.k s*C.t s^2)^2) := (C.ck.mul (C.ct.pow 2)).pow _
  have u : Continuous (fun s => 0.4*(1.30*R a)^2*C.t s^2) :=
    continuous_const.mul (C.ct.pow 2)
  have w : Continuous (fun s => 1.30*R a*C.testGain s) := continuous_const.mul C.cGain
  unfold gain bend bright vol
  erw [←sub_nonpos,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
    ←intervalIntegral.integral_sub ((i.sub j).intervalIntegrable _ _) (u.intervalIntegrable _ _)]
  have e : 1.30*R a*C.testGain C.r-1.30*R a*C.testGain C.l=0 := by
    simp [testGain,C.tl,C.tr]
  exact le_trans (transport C.lr.le w ((i.sub j).sub u) (fun s hs =>
    ⟨_,(C.dtestGain hs).const_mul _,C.gain_point m hs⟩)) e.le

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

variable (u : (C.size+Y.size)*(C.bend+Y.bend) ≤ 36*π)
include u

theorem pay_refined :
    0 ≤ mass a ω₀*(C.vol+Y.vol)-
      (1.56*(C.gain+Y.gain)*mix a ω₀^2+0.041*(C.vol+Y.vol))/2 := by
  have v : C.gain+Y.gain ≤ 0.4*(1.30*R a)^2*(C.vol+Y.vol) := by
    rw [mul_add]
    exact add_le_add (C.gain_bound (J.small u)) (Y.gain_bound (J.other_small u))
  linarith only [second_total C.band (add_nonneg C.vnn Y.vnn) v]

theorem fine : C.M+Y.M ≤ 0.45* |a| := by
  apply improve_twice J.bp (J.M_le u)
  linarith only [mul_nonneg (sq_nonneg β) (J.pay_refined u),J.total_gauge,
    C.refined le_rfl (J.small u),Y.refined le_rfl (J.other_small u)]

theorem final_control : C.M ≤ 0.45*(1/2) ∧ Y.M ≤ 0.45*(1/2) := by
  have h : |a| ≤ 1/2 := by rw [abs_le];constructor <;> linarith [C.band.lo,C.band.hi]
  constructor <;> linarith only [J.fine u,h,C.mn,Y.mn]

end Joined

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem close (m : C.M ≤ 0.45*(1/2)) (hs : s ∈ Ioo C.l C.r) :
    0.87 ≤ C.f s ∧ C.f s ≤ 1.12 :=
  ratio_last (C.fpos hs) (C.f_near C.captured hs) m

theorem support_close (m : C.M ≤ 0.45*(1/2)) (hs : s ∈ Ioo C.l C.r) :
    |C.error s| ≤ 0.54*C.M+0.013* |a| :=
  error_last (C.fpos hs) (C.f_near C.captured hs) m (C.rect hs).r₂_bound

theorem jump_le (m : C.M ≤ 0.45*(1/2)) :
    (1+edgeCos ω₀)* |C.mean-2*edgeCos ω₀*a*slope a ω₀| ≤
    (0.54*C.M+0.013* |a|)*C.weightInt := by
  have h : 0 < 1+edgeCos ω₀ := by linarith [C.band.edge_pos]
  rw [←C.diff_jump,weightInt,←intervalIntegral.integral_const_mul,←abs_of_pos h,←abs_mul,mul_sub]
  apply transport_abs C.lr.le (continuous_const.mul C.cdiff) (continuous_const.mul C.cg)
  intro s hs
  refine ⟨_,(C.ddiff hs).const_mul (1+edgeCos ω₀),?_⟩
  rw [abs_mul,abs_of_pos h,abs_mul,mul_left_comm]
  exact mul_le_mul (C.support_close m hs) (C.weight hs)
    (mul_nonneg h.le (abs_nonneg _)) (by have i := C.mn;positivity)

end Leaf

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Leaf.dtestGain
#print axioms ClosedSimilarity.Paired.Leaf.peak_limit
#print axioms ClosedSimilarity.Paired.Leaf.gain_point
#print axioms ClosedSimilarity.Paired.Leaf.gain_bound
#print axioms ClosedSimilarity.Paired.Joined.pay_refined
#print axioms ClosedSimilarity.Paired.Joined.fine
#print axioms ClosedSimilarity.Paired.Joined.final_control
#print axioms ClosedSimilarity.Paired.Leaf.close
#print axioms ClosedSimilarity.Paired.Leaf.support_close
#print axioms ClosedSimilarity.Paired.Leaf.jump_le
