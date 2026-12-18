import SolitonClassification.Turning.Coefficients

/-! # A differential bound on the frame error -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem residual_x (t : ℝ) : |vx t + wave t*py t| ≤ 0.000002 := by
  rw [defect_x,abs_le]
  have p2 := abs_le.mp (si_b 2 t)
  have p4 := abs_le.mp (si_b 4 t)
  have p6 := abs_le.mp (si_b 6 t)
  have p8 := abs_le.mp (si_b 8 t)
  have p10 := abs_le.mp (si_b 10 t)
  have p12 := abs_le.mp (si_b 12 t)
  have p14 := abs_le.mp (si_b 14 t)
  have p16 := abs_le.mp (si_b 16 t)
  have p18 := abs_le.mp (si_b 18 t)
  have p20 := abs_le.mp (si_b 20 t)
  have p22 := abs_le.mp (si_b 22 t)
  constructor <;> linarith

theorem px_top (t : ℝ) : px t ≤ 0.209-0.8*co 2 t := by
  unfold px
  have p0 := abs_le.mp (co_b 0 t)
  have p2 := abs_le.mp (co_b 2 t)
  have p4 := abs_le.mp (co_b 4 t)
  have p6 := abs_le.mp (co_b 6 t)
  have p8 := abs_le.mp (co_b 8 t)
  have p10 := abs_le.mp (co_b 10 t)
  have p12 := abs_le.mp (co_b 12 t)
  have p14 := abs_le.mp (co_b 14 t)
  have p16 := abs_le.mp (co_b 16 t)
  linarith

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem residual_y (t : ℝ) : |vy t - wave t*px t| ≤ 0.000004 := by
  rw [defect_y,abs_le]
  have p1 := abs_le.mp (si_b 1 t)
  have p3 := abs_le.mp (si_b 3 t)
  have p5 := abs_le.mp (si_b 5 t)
  have p7 := abs_le.mp (si_b 7 t)
  have p9 := abs_le.mp (si_b 9 t)
  have p11 := abs_le.mp (si_b 11 t)
  have p13 := abs_le.mp (si_b 13 t)
  have p15 := abs_le.mp (si_b 15 t)
  have p17 := abs_le.mp (si_b 17 t)
  have p19 := abs_le.mp (si_b 19 t)
  have p21 := abs_le.mp (si_b 21 t)
  have p23 := abs_le.mp (si_b 23 t)
  constructor <;> linarith

theorem py_bound (t : ℝ) : |slope t+2.184*py t| ≤ 0.0053 := by
  unfold py slope
  have p1 := abs_le.mp (co_b 1 t)
  have p3 := abs_le.mp (co_b 3 t)
  have p5 := abs_le.mp (co_b 5 t)
  have p7 := abs_le.mp (co_b 7 t)
  have p9 := abs_le.mp (co_b 9 t)
  have p11 := abs_le.mp (co_b 11 t)
  have p13 := abs_le.mp (co_b 13 t)
  have p15 := abs_le.mp (co_b 15 t)
  rw [abs_le]
  constructor <;> linarith

theorem drot_bound (a t : ℝ) : |drot a t| ≤ 0.000006 := by
  unfold drot
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have p := mul_le_mul (residual_x t) (abs_cos_le_one (ang t-a)) (abs_nonneg _) (by norm_num)
  have q := mul_le_mul (residual_y t) (abs_sin_le_one (ang t-a)) (abs_nonneg _) (by norm_num)
  linarith only [p,q]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem even_half (n : ℕ) :
    co ((2:ℤ)*n) (π/2) = (-1:ℝ)^n := by
  unfold co;push_cast
  rw [show 2*(n:ℝ)*(π/2)=(n:ℝ)*π by ring,cos_nat_mul_pi]

theorem odd_half (n : ℕ) :
    co ((2:ℤ)*n+1) (π/2) = 0 := by
  unfold co;push_cast
  rw [show (2*(n:ℝ)+1)*(π/2)=(n:ℝ)*π+π/2 by ring,cos_add,
    cos_pi_div_two,sin_nat_mul_pi];ring

theorem at_half : ang (π/2)=0 ∧ px (π/2)=0.99999994 ∧ py (π/2)=0 := by
  unfold ang px py
  have p0 : co 0 (π/2)=1 := by convert even_half 0 using 1 <;> norm_num
  have p1 : co 1 (π/2)=0 := by convert odd_half 0 using 1; norm_num
  have p2 : co 2 (π/2)=-1 := by convert even_half 1 using 1 <;> norm_num
  have p3 : co 3 (π/2)=0 := by convert odd_half 1 using 1; norm_num
  have p4 : co 4 (π/2)=1 := by convert even_half 2 using 1 <;> norm_num
  have p5 : co 5 (π/2)=0 := by convert odd_half 2 using 1; norm_num
  have p6 : co 6 (π/2)=-1 := by convert even_half 3 using 1 <;> norm_num
  have p7 : co 7 (π/2)=0 := by convert odd_half 3 using 1; norm_num
  have p8 : co 8 (π/2)=1 := by convert even_half 4 using 1 <;> norm_num
  have p9 : co 9 (π/2)=0 := by convert odd_half 4 using 1; norm_num
  have p10 : co 10 (π/2)=-1 := by convert even_half 5 using 1 <;> norm_num
  have p11 : co 11 (π/2)=0 := by convert odd_half 5 using 1; norm_num
  have p12 : co 12 (π/2)=1 := by convert even_half 6 using 1 <;> norm_num
  have p13 : co 13 (π/2)=0 := by convert odd_half 6 using 1; norm_num
  have p14 : co 14 (π/2)=-1 := by convert even_half 7 using 1 <;> norm_num
  have p15 : co 15 (π/2)=0 := by convert odd_half 7 using 1; norm_num
  have p16 : co 16 (π/2)=1 := by convert even_half 8 using 1 <;> norm_num
  norm_num [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Rotating the test vector by the comparison angle removes the
skew term from its differential equation. -/
theorem tracking (a t : ℝ) : |rot a t-cos a| ≤ 0.00002 := by
  have e : rot a (π/2)=0.99999994*cos a := by
    rw [rot,at_half.1,at_half.2.1,at_half.2.2,zero_sub,cos_neg,zero_mul,add_zero]
  have h := circle_range (rot_p a) (rot_d a) (drot_bound a) (π/2) t
  rw [e,abs_le] at h
  rw [abs_le]
  have c := abs_le.mp (abs_cos_le_one a)
  constructor <;> linarith [pi_lt_d4]

theorem track_x (t : ℝ) : |px t-cos (ang t)| ≤ 0.00002 := by
  simpa only [rot,sub_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero] using tracking (ang t) t

theorem track_y (t : ℝ) : |py t-sin (ang t)| ≤ 0.00002 := by
  have h := tracking (ang t-π/2) t
  rw [rot,sub_sub_cancel,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add,cos_sub,
    cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add] at h
  exact h

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem model_closure : |av (fun t => cos (ang t))| ≤ 0.0001 := by
  have c : Continuous (fun t => cos (ang t)) := by fun_prop
  have h := av_abs (px_c.fun_sub c) track_x
  rw [av_sub px_c c,px_avg,abs_le] at h
  rw [abs_le];constructor <;> linarith

theorem model_major (t : ℝ) : cos (ang t) ≤ 0.21-0.8*co 2 t := by
  linarith only [px_top t,(abs_le.mp (track_x t)).1]

theorem model_jump (t : ℝ) : |slope t+2.184*sin (ang t)| ≤ 0.0055 := by
  have h := abs_le.mp (py_bound t)
  have i := abs_le.mp (track_y t)
  rw [abs_le];constructor <;> linarith

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem explicit_reference : Reference ang wave slope :=
  ⟨model_angle,wave_d,slope_c,model_first,model_tail,model_energy,model_closure,model_major,
    model_jump,model_remainder,model_one,model_two⟩

/-- A phase exists for every closed, zero-turn, low-energy profile.
No condition is imposed on its curvature signs or its normal velocity. -/
theorem control {θ k : ℝ → ℝ} (h : ClosedAngle θ k)
    (cap : (∫ t in (0:ℝ)..tau,k t^2) ≤ 18) :
    ∃ a : ℝ, raw (fun t => k (t+a)-wave t) ≤ 0.477 := by
  rw [av_def,←rsq] at cap
  exact aligned h cap explicit_reference

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.residual_x
#print axioms ClosedSimilarity.Turning.px_top
#print axioms ClosedSimilarity.Turning.residual_y
#print axioms ClosedSimilarity.Turning.py_bound
#print axioms ClosedSimilarity.Turning.drot_bound
#print axioms ClosedSimilarity.Turning.at_half
#print axioms ClosedSimilarity.Turning.tracking
#print axioms ClosedSimilarity.Turning.track_x
#print axioms ClosedSimilarity.Turning.track_y
#print axioms ClosedSimilarity.Turning.model_closure
#print axioms ClosedSimilarity.Turning.model_major
#print axioms ClosedSimilarity.Turning.model_jump
#print axioms ClosedSimilarity.Turning.explicit_reference
#print axioms ClosedSimilarity.Turning.control
