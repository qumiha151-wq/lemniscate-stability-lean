import LengthGrowth.Smoothing.ArclengthJets

/-! # Two elementary one-dimensional estimates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem mean_gap {f h : ℝ → ℝ}
    (d : ∀ x,HasDerivAt f (h x) x) (ch : Continuous h)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |f x-(∫ y in (0:ℝ)..1,f y)| ≤ ∫ y in (0:ℝ)..1,|h y| := by
  have cf := continuous_iff_continuousAt.mpr (fun u => (d u).continuousAt)
  have b := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun y => f x-f y) (a:=0) (b:=1) (C:=∫ y in (0:ℝ)..1,‖h y‖) (by
      intro y hy
      rw [uIoc_of_le zero_le_one] at hy
      exact interval_oscillation_le d ch hx ⟨hy.1.le,hy.2⟩)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
    (cf.intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at b
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using b

theorem sq_oscillation {f h : ℝ → ℝ}
    (d : ∀ x,HasDerivAt f (h x) x) (ch : Continuous h)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    f x^2 ≤ (∫ y in (0:ℝ)..1,f y^2)+2*(∫ y in (0:ℝ)..1,|f y| * |h y|) := by
  have cf := continuous_iff_continuousAt.mpr (fun y => (d y).continuousAt)
  have dd (y : ℝ) : HasDerivAt (fun x => f x^2) (2*(f y*h y)) y := by
    apply ((d y).pow 2).congr_deriv
    norm_num;ring
  have b := mean_gap dd (by fun_prop) hx
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),intervalIntegral.integral_const_mul] at b
  linarith only [(abs_le.mp b).2]

theorem abs_cs {f h : ℝ → ℝ} (cf : Continuous f) (ch : Continuous h) :
    (∫ y in (0:ℝ)..1,|f y| * |h y|)^2 ≤
      (∫ y in (0:ℝ)..1,f y^2)*(∫ y in (0:ℝ)..1,h y^2) := by
  simpa only [sq_abs] using interval_integral_mul_sq_le cf.abs ch.abs (a:=0) (b:=1) zero_le_one

theorem periodic_ibp {f h u v : ℝ → ℝ}
    (df : ∀ x,HasDerivAt f (u x) x) (dh : ∀ x,HasDerivAt h (v x) x)
    (cu : Continuous u) (cv : Continuous v) (pf : f 1=f 0) (ph : h 1=h 0) :
    (∫ x in (0:ℝ)..1,f x*v x)= -(∫ x in (0:ℝ)..1,u x*h x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => df x)
    (fun x _ => dh x) (cu.intervalIntegrable ..) (cv.intervalIntegrable ..),
    pf,ph,sub_self,zero_sub]

variable (g : PeriodicRegularPosition) (i : ℕ)

theorem K_zero_mean : (∫ x in (0:ℝ)..1,K g (i+1) x)=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => K_d g i x)
    ((K_c g _).intervalIntegrable ..),K_ends,sub_self]

theorem shifted_convexity (a : ℝ) :
    A g (i+1)^2 ≤ (∫ x in (0:ℝ)..1,(K g i x-a)^2)*A g (i+2) := by
  have p : (∫ x in (0:ℝ)..1,(K g i x-a)*K g (i+2) x)= -A g (i+1) := by
    have df (x : ℝ) : HasDerivAt (fun t => K g i t-a) (K g (i+1) x) x :=
      (K_d g i x).sub_const a
    have e : (fun t => K g i t-a) 1=(fun t => K g i t-a) 0 := by simp only [K_ends]
    rw [periodic_ibp df (K_d g (i+1)) (K_c g _) (K_c g _) e (K_ends g (i+1))]
    simp only [A,sq]
  have b : Continuous (fun x => K g i x-a) := (K_c g i).sub continuous_const
  have h := interval_integral_mul_sq_le b (K_c g (i+2)) (a:=0) (b:=1) zero_le_one
  rw [p,neg_sq] at h
  exact h

theorem log_convexity : A g (i+1)^2 ≤ A g i*A g (i+2) := by
  simpa only [sub_zero,A] using shifted_convexity g i 0

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.log_convexity
#print axioms LengthGrowth.Smoothing.sq_oscillation
