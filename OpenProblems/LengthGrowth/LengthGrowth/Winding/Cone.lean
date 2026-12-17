import LengthGrowth.Winding.Distribution

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L b d z : ℝ} {k : ℝ → ℝ} {X T : ℝ → ℂ} {f : ℂ → ℝ}

/-- The length integral of a nonnegative Lipschitz observable controls
its peak if the observable vanishes at the starting point. -/
theorem Arc.cone (a : Arc L k X T) (hf : Test f) (hn : ∀ x, 0 ≤ f x)
    (h0 : f 0 = 0) (hz : z ∈ Icc (0:ℝ) 1) :
    f (X z)^2/2 ≤ L * ∫ u in (0:ℝ)..1, f (X u) := by
  have hl := a.pos
  let h := f (X z)
  let w := z - h/L
  have hh : 0 ≤ h := hn _
  have hw : 0 ≤ w := by
    have e := hf (X z) 0
    rw [h0,sub_zero,sub_zero] at e
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hl, mul_comm]
    exact (le_abs_self h).trans (e.trans (a.dist hz.1))
  have hw' : w ≤ z := sub_le_self _ (by positivity)
  have hc := hf.cont.comp a.cont
  have h₁ : (∫ u in w..z, L * (u-w)) ≤ ∫ u in w..z, f (X u) := by
    apply intervalIntegral.integral_mono_on hw'
      ((show Continuous (fun u => L * (u-w)) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro u hu
    have dx := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (a.dx x).hasDerivWithinAt)
      (C := L) (fun x _ => by
        rw [norm_mul,a.unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl])
      (mem_univ u) (mem_univ z)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)] at dx
    have h₂ := (abs_le.mp ((hf _ _).trans dx)).2
    have e : L * (u-w) = f (X z) - L * (z-u) := by unfold w h; field_simp; ring
    rw [e]
    exact sub_le_comm.mp h₂
  have h₂ := h₁.trans (intervalIntegral.integral_mono_interval hw hw' hz.2
    (Eventually.of_forall fun _ => hn _) (hc.intervalIntegrable _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ hl.le)
  have hd (x : ℝ) : HasDerivAt (fun u => L*(u-w)^2/2) (L*(x-w)) x := by
    apply (((((hasDerivAt_id' x).sub_const w).pow 2).const_mul L).div_const 2).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => L*(x-w)) by fun_prop).intervalIntegrable _ _)]
  apply le_of_eq
  unfold w h
  field_simp
  ring

def outside (b : ℝ) (x : ℂ) := max (|x.re|-b) 0

theorem outside_test (b : ℝ) : Test (outside b) := by
  intro u v
  have h := (abs_abs_sub_abs_le_abs_sub u.re v.re).trans (re_test u v)
  unfold outside
  rw [abs_le] at h ⊢
  constructor <;> rcases le_total (|u.re|-b) 0 with h₁|h₁ <;>
    rcases le_total (|v.re|-b) 0 with h₂|h₂ <;>
    simp only [max_eq_left,max_eq_right,h₁,h₂] <;> linarith [norm_nonneg (u-v)]

theorem outside_reflected (b : ℝ) : reflect (outside b) = outside b := by
  funext x
  simp only [reflect,pair,outside,neg_re,conj_re,abs_neg]
  ring

theorem outside_uniform (hb : 1 ≤ b) : uniform (outside b) = 0 := by
  have h (s : ℝ) : outside b (circle s) = 0 := by
    apply max_eq_right
    apply sub_nonpos.mpr
    exact (abs_re_le_norm _).trans (by rw [circle_norm]; exact hb)
  simp [uniform,h]

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Arc.cone
#print axioms LengthGrowth.Winding.outside_test
#print axioms LengthGrowth.Winding.outside_reflected
#print axioms LengthGrowth.Winding.outside_uniform
