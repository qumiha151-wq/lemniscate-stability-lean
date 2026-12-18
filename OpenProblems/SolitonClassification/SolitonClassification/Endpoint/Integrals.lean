import SolitonClassification.Endpoint.Determinant

/-! # Transport and two moment identities -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

variable {l r : ℝ} {F g : ℝ → ℝ}

/-- The one-sided differential inequality is used only on the open arc.
The derivative need not be bounded near a curvature zero. -/
theorem transport (lr : l ≤ r) (cf : Continuous F) (cg : Continuous g)
    (h : ∀ s ∈ Ioo l r, ∃ v, HasDerivAt F v s ∧ g s ≤ v) :
    (∫ s in l..r,g s) ≤ F r-F l := by
  let P (s : ℝ) := ∫ t in l..s,g t
  have dp (s : ℝ) : HasDerivAt P (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun s => (dp s).continuousAt
  have mono : MonotoneOn (F-P) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cf.sub cp).continuousOn
    · rw [interior_Icc]
      intro s hs
      obtain ⟨v,dv,_⟩ := h s hs
      exact (dv.sub (dp s)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    obtain ⟨v,dv,b⟩ := h s hs
    rw [(dv.sub (dp s)).deriv]
    exact sub_nonneg.mpr b
  have w := mono (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) lr
  simp only [Pi.sub_apply,P,intervalIntegral.integral_same] at w
  linarith

theorem transport_abs (lr : l ≤ r) (cf : Continuous F) (cg : Continuous g)
    (h : ∀ s ∈ Ioo l r, ∃ v, HasDerivAt F v s ∧ |v| ≤ g s) :
    |F r-F l| ≤ ∫ s in l..r,g s := by
  rw [abs_le]
  constructor
  · rw [←intervalIntegral.integral_neg]
    apply transport lr cf cg.neg
    intro s hs
    obtain ⟨v,dv,b⟩ := h s hs
    exact ⟨v,dv,(abs_le.mp b).1⟩
  have m : (∫ s in l..r,-g s) ≤ -F r- -F l := by
    apply transport lr cf.neg cg.neg
    intro s hs
    obtain ⟨v,dv,b⟩ := h s hs
    exact ⟨-v,dv.neg,neg_le_neg (abs_le.mp b).2⟩
  rw [intervalIntegral.integral_neg] at m
  linarith

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

def M := 6/5*(∫ s in l..r,|C.Q s|)
def bend := ∫ s in l..r,C.k s^2
def cost := ∫ s in l..r,C.Q s^2

theorem mn : 0 ≤ C.M :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg C.lr.le (fun _ _ => abs_nonneg _))
theorem bn : 0 ≤ C.bend :=
  intervalIntegral.integral_nonneg C.lr.le (fun _ _ => sq_nonneg _)
theorem cn : 0 ≤ C.cost :=
  intervalIntegral.integral_nonneg C.lr.le (fun _ _ => sq_nonneg _)

theorem cost_bound (h : ∀ s ∈ Ioo l r,C.f s ≤ 1+C.M/2) :
    C.cost ≤ 4*budget C.M*a^2*C.bend := by
  have cg : Continuous (fun s => C.Q s^2/4-budget C.M*a^2*C.k s^2) :=
    ((C.cQ.pow 2).div_const 4).sub (continuous_const.mul (C.ck.pow 2))
  have j := transport C.lr.le C.cdet cg
    (fun s hs => ⟨_,C.ddet hs,C.determinant_bound hs C.mn (h s hs)⟩)
  rw [intervalIntegral.integral_sub (f := fun s => C.Q s^2/4)
      (g := fun s => budget C.M*a^2*C.k s^2) (((C.cQ.pow 2).div_const 4).intervalIntegrable _ _)
      ((continuous_const.mul (C.ck.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul,C.detl,C.detr] at j
  unfold cost bend
  linarith

theorem msq : C.M^2 ≤ (6/5)^2*(r-l)*C.cost := by
  have j := LowBending.interval_integral_mul_sq_le (continuous_const (y := (1:ℝ)))
    C.cQ.abs C.lr.le
  simp only [one_mul,one_pow,sq_abs,intervalIntegral.integral_const,smul_eq_mul,mul_one] at j
  rw [M,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left j (sq_nonneg _)

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem force_work : (∫ s in l..r,C.k s*C.w s) = r-l := by
  have d (s : ℝ) : HasDerivAt (fun x => x-C.z x) (C.k s*C.w s) s := by
    apply ((hasDerivAt_id' s).sub (C.dz s)).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => d s) ((C.ck.mul C.cw).intervalIntegrable _ _),C.zl,C.zr,sub_zero,sub_zero]

theorem force_square : (∫ s in l..r,C.w s^2) = C.bend/2 := by
  let p (s : ℝ) := C.k s^2/2*C.z s-C.v s*C.w s
  have d (s : ℝ) : HasDerivAt p (C.k s^2/2-C.w s^2) s := by
    apply (((((C.dk s).pow 2).div_const 2).mul (C.dz s)).sub
      ((C.dv s).mul (C.dw s))).congr_deriv
    simp only [Pi.pow_apply]
    ring
  have f : Continuous (fun s => C.k s^2/2) := (C.ck.pow 2).div_const 2
  have g : Continuous (fun s => C.w s^2) := C.cw.pow 2
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
    (fun s _ => d s) ((f.sub g).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (f.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    intervalIntegral.integral_div] at j
  simp only [p,C.zl,C.zr,C.wl,C.wr,mul_zero,sub_zero] at j
  exact (sub_eq_zero.mp j).symm

theorem length_bend : 2*(r-l)^2 ≤ C.bend^2 := by
  have h := LowBending.interval_integral_mul_sq_le C.ck C.cw C.lr.le
  rw [C.force_work,C.force_square] at h
  unfold bend at *
  linarith

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem turn_integral : (∫ s in l..r,C.k s)=ω₀*π := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => C.dθ s)
    (C.ck.intervalIntegrable _ _),C.left,C.right,sub_zero]

theorem hgt_integral : (∫ s in l..r,C.k s*sin (C.x s))=2*ω₀ := by
  have d (s : ℝ) : HasDerivAt (fun t => -ω₀*cos (C.x t)) (C.k s*sin (C.x s)) s := by
    apply (((C.dx s).cos).const_mul (-ω₀)).congr_deriv
    have w := C.band.pos
    field_simp
  have f := C.ck
  have g := C.cx
  have c : Continuous (fun s => C.k s*sin (C.x s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    (c.intervalIntegrable _ _),C.xl,C.xr,cos_zero,cos_pi]
  ring

theorem bend_cauchy : C.bend^2 ≤ ω₀*π*(∫ s in l..r,C.k s^3) := by
  let h (s : ℝ) := √(C.k s)
  have f : Continuous h := by have ck := C.ck; unfold h; fun_prop
  have v := LowBending.interval_integral_mul_sq_le f (C.ck.mul f) C.lr.le
  have j (s : ℝ) (hs : s ∈ uIcc l r) : h s^2=C.k s :=
    Real.sq_sqrt (C.knn (by rwa [uIcc_of_le C.lr.le] at hs))
  have e : (∫ s in l..r,h s*(C.k*h) s)=C.bend := by
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [Pi.mul_apply]
    linear_combination C.k s*j s hs
  have g : (∫ s in l..r,(C.k*h) s^2)=∫ s in l..r,C.k s^3 := by
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [Pi.mul_apply,mul_pow,j s hs]
    ring
  rwa [e,g,intervalIntegral.integral_congr j,C.turn_integral] at v

end Arc

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.transport
#print axioms ClosedSimilarity.Endpoint.transport_abs
#print axioms ClosedSimilarity.Endpoint.Arc.cost_bound
#print axioms ClosedSimilarity.Endpoint.Arc.msq
#print axioms ClosedSimilarity.Endpoint.Arc.force_work
#print axioms ClosedSimilarity.Endpoint.Arc.force_square
#print axioms ClosedSimilarity.Endpoint.Arc.length_bend
#print axioms ClosedSimilarity.Endpoint.Arc.hgt_integral
#print axioms ClosedSimilarity.Endpoint.Arc.bend_cauchy
