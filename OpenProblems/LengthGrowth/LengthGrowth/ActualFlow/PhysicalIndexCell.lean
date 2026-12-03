import LengthGrowth.ActualFlow.ClampedCurvatureCell
import LengthGrowth.ActualFlow.ForcedUnitCell

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow.RectangularSpectrum

def cellCost (c : ClosedFrenetCurve) (a b : ℝ) :=
  (b-a)*(∫s in a..b,(c.curvature s)^2)+(b-a)^5*(∫s in a..b,(c.force s)^2)

private theorem scaled_square_integral (g : ℝ → ℝ) {h a : ℝ} (hn : h≠0) (C : ℝ) :
    (∫t in (0:ℝ)..1,(C*g (h*t+a))^2)=C^2/h*(∫s in a..h+a,(g s)^2) := by
  simp only [mul_pow,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_add (fun s=>(g s)^2) hn a]
  simp only [mul_zero,zero_add,mul_one,smul_eq_mul]
  ring

/-- The dimensionless mass condition gives the required curvature control
on every nondegenerate physical arclength interval of the closed curve. -/
theorem cell_curvature_control (c : ClosedFrenetCurve) {a b : ℝ} (ab : a<b)
    (cost : cellCost c a b≤1/4096) {s : ℝ} (hs : s∈Icc a b) :
    (b-a)*|c.curvature s|≤1/2 := by
  let h:=b-a
  have hp : 0<h:=sub_pos.mpr ab
  let τ (t : ℝ) := h*t+a
  let z (t : ℝ) := h*c.curvature (τ t)
  let j (t : ℝ) := h^2*c.curvature₁ (τ t)
  let f (t : ℝ) := h^3*c.force (τ t)
  have dt (t : ℝ) : HasDerivAt τ h t := by
    simpa [τ] using ((hasDerivAt_id t).const_mul h).add_const a
  have dz (t : ℝ) : HasDerivAt z (j t) t := by
    apply (((c.curvature_deriv _).comp t (dt t)).const_mul h).congr_deriv
    dsimp [j]
    ring
  have dj (t : ℝ) : HasDerivAt j (f t-z t^3/2) t := by
    apply (((c.curvature₁_deriv _).comp t (dt t)).const_mul (h^2)).congr_deriv
    dsimp [f,z,ClosedFrenetCurve.force]
    ring
  have cf : Continuous f := continuous_const.mul (c.force_continuous.comp (continuous_iff_continuousAt.mpr (fun t=>(dt t).continuousAt)))
  have small : (∫t in (0:ℝ)..1,(z t)^2)+(∫t in (0:ℝ)..1,(f t)^2)≤1/4096 := by
    dsimp only [z,f,τ]
    rw [scaled_square_integral _ hp.ne',scaled_square_integral _ hp.ne',show h+a=b by dsimp [h];ring]
    rw [show h^2/h=h by field_simp,show (h^3)^2/h=h^5 by field_simp]
    exact cost
  have unit : (s-a)/h∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hs.1) hp.le,(div_le_one hp).mpr (by dsimp [h];linarith [hs.2])⟩
  have bound:=forced_unit_curvature dz dj cf small _ unit
  change |h*c.curvature (h*((s-a)/h)+a)|≤1/2 at bound
  rw [show h*((s-a)/h)+a=s by field_simp;ring,abs_mul,abs_of_pos hp] at bound
  exact bound

theorem physical_clamped_cell (c : ClosedFrenetCurve) {a b : ℝ} (ab : a≤b)
    (cost : cellCost c a b≤1/4096) {v j q : ℝ → ℝ}
    (dv : ∀t,HasDerivAt v (j t) t) (dj : ∀t,HasDerivAt j (q t) t)
    (cq : Continuous q) (v0 : v a=0) (j0 : j a=0) :
    0≤∫t in a..b,(q t)^2/2-7/2*(c.curvature t)^4*(v t)^2 := by
  rcases ab.eq_or_lt with rfl|lt
  · simp
  have pos:=sub_pos.mpr lt
  have bound (s : ℝ) (hs : s∈Icc a b) : |c.curvature s|≤(1/2)/(b-a) :=
    (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using cell_curvature_control c lt cost hs)
  exact clamped_small_curvature lt.le dv dj cq c.curvature_continuous v0 j0 (by positivity)
    bound (by rw [mul_comm,div_mul_cancel₀ _ pos.ne'])

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.cell_curvature_control
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.physical_clamped_cell
