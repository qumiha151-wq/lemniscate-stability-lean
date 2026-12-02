import SolitonClassification.RationalSeamPrimitive
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
open Set SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

theorem positive_period_obstruction {u : Triple} (hu : u∈box) {δ H : ℝ}
    (root : residual δ u=0) (hH : 0<H) (px : Function.Periodic (rotatingX (seed u)) H)
    (py : Function.Periodic (rotatingY (seed u)) H) :
    ∃n : ℕ,0<n ∧ ∃m : ℤ,H=(n:ℝ)*(2*u 2) ∧ (n:ℝ)*δ=(m:ℝ)*Real.pi := by
  obtain ⟨n,m,hn,hol⟩:=position_period_obstruction hu root px py
  have h : (0:ℝ)<n := by
    by_contra! le
    have := mul_nonpos_of_nonpos_of_nonneg le (show 0≤2*u 2 by linarith [time_positive hu])
    linarith
  have pos : 0<n := by exact_mod_cast h
  lift n to ℕ using pos.le
  exact ⟨n,by exact_mod_cast pos,m,by simpa using hn,by push_cast at hol;nlinarith⟩

theorem positive_period_iff_rational_seam {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) :
    (∃H>0,Function.Periodic (rotatingX (seed u)) H ∧ Function.Periodic (rotatingY (seed u)) H) ↔
      ∃r : ℚ,(r:ℝ)=δ/Real.pi := by
  constructor
  · rintro ⟨H,hH,px,py⟩
    obtain ⟨n,pn,m,_,angle⟩:=positive_period_obstruction hu root hH px py
    refine ⟨(m:ℚ)/n,?_⟩
    push_cast
    apply (div_eq_div_iff (show (n:ℝ)≠0 by exact_mod_cast pn.ne') Real.pi_ne_zero).mpr
    linarith [show δ*(n:ℝ)=(n:ℝ)*δ by ring]
  · rintro ⟨r,eq⟩
    have nz : (r.den:ℝ)≠0 := by exact_mod_cast r.den_nz
    rw [Rat.cast_def] at eq
    have angle := (div_eq_div_iff nz Real.pi_ne_zero).mp eq
    have hol : (r.den:ℝ)*(2*δ)=(r.num:ℝ)*(2*Real.pi) := by nlinarith
    exact ⟨(r.den:ℝ)*(2*u 2),mul_pos (by exact_mod_cast r.den_pos)
      (by linarith [time_positive hu]),rotating_position_periodic (variable_seam_return root) r.den r.num hol⟩

theorem irrational_seam_has_no_positive_period {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) (irr : Irrational (δ/Real.pi)) :
    ¬∃H>0,Function.Periodic (rotatingX (seed u)) H ∧ Function.Periodic (rotatingY (seed u)) H := by
  exact fun h => irr ((positive_period_iff_rational_seam hu root).mp h)

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.positive_period_iff_rational_seam
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.irrational_seam_has_no_positive_period
