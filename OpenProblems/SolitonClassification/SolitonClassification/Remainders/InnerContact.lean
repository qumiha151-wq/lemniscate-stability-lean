import SolitonClassification.Remainders.LocalLoad

/-! # Transfer the local estimate back to the point of maximum radius -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Circuit}

def contactScale := 1+4/D^2

theorem contact_large : 1≤contactScale := by
  unfold contactScale
  have := D_pos
  exact le_add_of_nonneg_right (by positivity)

theorem normalizing_factor (f : Farthest p x) (l : Large p δ C)
    (k : axisError C*δ^2≤1/2) (i : 0<c) (e : c^6*p.z.R x=1) :
    c^2≤contactScale*δ ∧ c/p.A≤contactScale*δ^2 := by
  have t : 1/2≤‖position p (x/p.A)‖ := by linarith only [f.low l,k]
  have a := mul_le_mul_of_nonneg_left t D_pos.le
  rw [position_size] at a
  have b := pow_le_pow_left₀ (mul_nonneg D_pos.le (by norm_num)) a 2
  rw [circuit_radius p l.unit,mul_div_cancel₀ _ p.Ap.ne',le_div_iff₀ p.Hp] at b
  have v : c^6≤4/D^2*δ^3 := by
    rw [l.cube,mul_one_div,le_div_iff₀ p.Hp,le_div_iff₀ (sq_pos_of_pos D_pos)]
    linarith only [mul_le_mul_of_nonneg_left b (pow_pos i 6).le,e]
  have u := contact_large
  have q := l.pos
  have h : 4/D^2≤contactScale^3 :=
    (show 4/D^2≤contactScale by unfold contactScale;linarith only).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ u (by decide : 1≤(3:ℕ)))
  have m : c^2≤contactScale*δ := by
    apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
    rw [mul_pow,←pow_mul]
    exact v.trans (mul_le_mul_of_nonneg_right h (pow_pos q 3).le)
  refine ⟨m,?_⟩
  have r := p.Ap
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,p.A_sq,div_eq_mul_one_div,←l.cube,mul_pow]
  have n := mul_le_mul_of_nonneg_right m (pow_pos q 3).le
  linarith only [n,mul_le_mul_of_nonneg_right (show contactScale≤contactScale^2 by
    nlinarith only [u]) (pow_pos q 4).le]

end

/-! ## The local stress window in the original scale -/

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Circuit}

def innerCap (C : ℝ) := 1+contactScale*(1000000*C)^2
theorem cap_ge (C : ℝ) : 1≤ innerCap C :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans contact_large) (sq_nonneg _))

def reach (C : ℝ) := 8*constants.T*innerCap C*contactScale

theorem force_room (l : Large p δ C) (i : c^2≤contactScale*δ)
    (u : 2*contactScale^2*innerCap C*δ^2≤constants.d) :
    (c^4*p.a+|c^4*p.b|)*innerCap C≤constants.d := by
  have a : |p.b|≤1 := by nlinarith only [l.unit,sq_abs p.b,sq_nonneg p.a]
  rw [abs_mul,abs_of_nonneg (show 0≤c^4 by positivity),←mul_add]
  have h := zero_le_one.trans (cap_ge C)
  apply le_trans _ u
  have k := pow_le_pow_left₀ (sq_nonneg c) i 2
  rw [←pow_mul,show (2:ℕ)*2=4 by decide,mul_pow] at k
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show p.a+|p.b|≤2 by linarith only [a,p.a_le]) (show 0≤c^4 by positivity)) h,
    mul_le_mul_of_nonneg_right k h]

theorem threshold_reached (l : Large p δ C) (i : c^2≤contactScale*δ) (j : 0<c)
    (q : innerCap C<size (p.z.rescale c j) y) :
    gate C δ≤radius p.slow.W (c*y/p.A) := by
  have r := l.pos
  have t := zero_lt_one.trans_le contact_large
  have h := l.large
  apply (sq_le_sq₀ (by unfold gate;positivity) (Real.sqrt_nonneg _)).mp
  change gate C δ^2≤radius p.slow.W (c*y/p.A)^2
  rw [radius_sq]
  change _≤p.slow.w (c*y/p.A)
  rw [p.scaled_size,mul_div_cancel₀ _ p.Ap.ne',div_eq_mul_one_div,←l.cube,
    gate,mul_pow]
  rw [Radius.scaled_size,innerCap] at q
  have w := mul_le_mul_of_nonneg_right i (size_nn p.z (c*y))
  have a : (1000000*C)^2≤δ*size p.z (c*y) := by
    apply le_of_mul_le_mul_left _ t
    linarith only [q,w]
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg δ)]

end

/-! ## Transfer the upper bound back to the point of maximum radius -/

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Circuit}
theorem nearby (f : Farthest p x) (l : Large p δ C) (k : axisError C*δ^2≤1/2)
    (u : 2*contactScale^2*innerCap C*δ^2≤constants.d) :
    ∃ t, |x/p.A-t|≤reach C*δ^2 ∧ gate C δ≤radius p.slow.W t := by
  obtain ⟨c,j,e⟩ := Radius.normalize (positive_load p.ap f)
  obtain ⟨i,b⟩ := normalizing_factor f l k j e
  have a (s : ℝ) : (p.z.rescale c j).R s≤1 := by
    rw [scaled_load]
    exact (mul_le_mul_of_nonneg_left (f _) (pow_pos j 6).le).trans_eq e
  have r : (p.z.rescale c j).R (x/c)=1 := by
    rw [scaled_load,mul_div_cancel₀ _ j.ne',e]
  obtain ⟨y,d,q⟩ := local_contact (mul_pos (pow_pos j 4) p.ap)
    (cap_ge C) a r (force_room l i u)
  refine ⟨_,?_,threshold_reached l i j q⟩
  have m : x/p.A-c*y/p.A= -(y-x/c)*(c/p.A) := by
    have := p.Ap
    field_simp
    ring
  rw [m,abs_mul,abs_neg,abs_of_pos (div_pos j p.Ap)]
  have v := constants.tp
  have g := zero_lt_one.trans_le (cap_ge C)
  exact (mul_le_mul d b (div_pos j p.Ap).le (by positivity)).trans_eq (by unfold reach;ring)

theorem motion_lip (z : Motion) (s t : ℝ) : ‖z.Y s-z.Y t‖≤|s-t| := by
  rw [←Real.norm_eq_abs,←one_mul ‖s-t‖]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (z.dY x).hasDerivWithinAt) (fun x _ => (z.unit x).le)
    (mem_univ _) (mem_univ _)

def radiusCost (C : ℝ) := D*axisError C+reach C

theorem reach_pos (C : ℝ) : 0<reach C := by
  have := zero_lt_one.trans_le (cap_ge C)
  have := zero_lt_one.trans_le contact_large
  have := constants.tp
  unfold reach
  positivity

theorem local_radius (f : Farthest p x) (l : Large p δ C) (k : axisError C*δ^2≤1/2)
    (u : 2*contactScale^2*innerCap C*δ^2≤constants.d) :
    |‖p.slow.Y (x/p.A)‖-D|≤radiusCost C*δ^2 := by
  obtain ⟨t,w,m⟩ := nearby f l k u
  have b := (norm_sub_norm_le ..).trans ((motion_lip p.slow _ _).trans w)
  have r : ‖position p t‖≤1+axisError C*δ^2 := by
    have := l.large
    have q : 0≤axisError C*δ^2 := by unfold axisError;positivity
    nlinarith only [l.upper t m,q]
  have h := mul_le_mul_of_nonneg_left r D_pos.le
  have v := mul_le_mul_of_nonneg_left (f.low l) D_pos.le
  rw [position_size] at h
  rw [mul_add,position_size] at v
  rw [abs_le,radiusCost]
  constructor <;> linarith only [v,h,b,mul_nonneg (reach_pos C).le (sq_nonneg δ)]

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.normalizing_factor
#print axioms ClosedSimilarity.Limits.Remainders.threshold_reached
#print axioms ClosedSimilarity.Limits.Remainders.nearby
#print axioms ClosedSimilarity.Limits.Remainders.local_radius
