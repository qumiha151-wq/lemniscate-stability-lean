import LengthGrowth.ActualFlow.GraphHessianCoercivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set
namespace LengthGrowth.ActualFlow.RectangularSpectrum

/-- Two small values at separated points, and a bound for the variation
of the derivative, control the amplitude everywhere on the unit interval. -/
theorem unit_interval_amplitude {z j : ℝ → ℝ} {A V l r : ℝ}
    (d : ∀s∈Icc (0:ℝ) 1, HasDerivAt z (j s) s)
    (hl : l∈Icc (0:ℝ) (1/4)) (hr : r∈Icc (3/4:ℝ) 1)
    (zl : |z l|≤2*A) (zr : |z r|≤2*A) (v0 : 0≤V)
    (variation : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1, |j s-j t|≤V) :
    ∀s∈Icc (0:ℝ) 1, |z s|≤10*A+V := by
  have A0 : 0≤A := by linarith [abs_nonneg (z l)]
  have lr : l < r := by linarith [hl.2,hr.1]
  have sub : Icc l r ⊆ Icc (0:ℝ) 1 := fun _ h=>⟨hl.1.trans h.1,h.2.trans hr.2⟩
  obtain ⟨w,hw,slope⟩:=exists_hasDerivAt_eq_slope z j lr
    (fun s hs=>(d s (sub hs)).continuousAt.continuousWithinAt)
    (fun s hs=>d s (sub ⟨hs.1.le,hs.2.le⟩))
  have len : 1/2≤r-l := by linarith [hl.2,hr.1]
  have num : |z r-z l|≤4*A := (abs_sub _ _).trans (by linarith)
  have jw : |j w|≤8*A := by
    rw [slope,abs_div,abs_of_pos (sub_pos.mpr lr),div_le_iff₀ (sub_pos.mpr lr)]
    nlinarith [mul_nonneg A0 (sub_nonneg.mpr len)]
  have jb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖j s‖≤8*A+V := by
    have tri := abs_add_le (j s-j w) (j w)
    rw [sub_add_cancel] at tri
    change |j s|≤_
    linarith [variation s hs w (sub ⟨hw.1.le,hw.2.le⟩)]
  intro s hs
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(d t ht).hasDerivWithinAt) jb (convex_Icc 0 1)
    (show l∈Icc (0:ℝ) 1 from ⟨hl.1,by linarith [hl.2]⟩) hs
  have sl : |s-l|≤1 := abs_le.mpr ⟨by linarith [hl.2,hs.1],by linarith [hl.1,hs.2]⟩
  have pos : 0≤8*A+V := by linarith
  change |z s-z l|≤(8*A+V)*|s-l| at h
  have tri := abs_add_le (z s-z l) (z l)
  rw [sub_add_cancel] at tri
  linarith [mul_le_of_le_one_right pos sl]

theorem small_interval_absorption {M A B a : ℝ} (m : 0≤M) (a0 : a≤1)
    (ha : A≤1/64) (hb : B≤1/64) (est : M≤10*A+B+a*M/2) : M≤1/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr a0) m]

theorem record_dissipation_cube {L E D v : ℝ} (hL : 0<L) (hE : 0≤E) (hD : 0≤D)
    (inc : L*D≤E*v) (cs : v^2≤2*E*D) : L^5*D≤2*(E*L)^3 := by
  rcases hD.eq_or_lt with z|pos
  · rw [←z,mul_zero]
    positivity
  · have sq := pow_le_pow_left₀ (mul_nonneg hL.le hD) inc (n:=2)
    have es := mul_le_mul_of_nonneg_left cs (sq_nonneg E)
    have t : (L^2*D)*D≤(2*E^3)*D := by nlinarith only [sq,es]
    have q := (mul_le_mul_iff_left₀ pos).mp t
    nlinarith only [mul_le_mul_of_nonneg_right q (pow_nonneg hL.le 3)]

theorem circle_hessian_symbol (x : ℝ) :
    x^4-(5/2:ℝ)*x^2+1=(x^2-1/2)*(x^2-2) := by ring

theorem circle_hessian_negative_iff (x : ℝ) :
    x^4-(5/2:ℝ)*x^2+1<0 ↔ 1/2<x^2 ∧ x^2<2 := by
  rw [circle_hessian_symbol,mul_neg_iff]
  constructor
  · rintro (⟨h,j⟩|⟨h,j⟩) <;> constructor <;> linarith
  · rintro ⟨h,j⟩
    exact Or.inl ⟨by linarith,by linarith⟩

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.unit_interval_amplitude
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.record_dissipation_cube
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.circle_hessian_negative_iff
