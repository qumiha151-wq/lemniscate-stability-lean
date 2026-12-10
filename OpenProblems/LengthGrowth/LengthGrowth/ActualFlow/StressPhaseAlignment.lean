import LengthGrowth.ActualFlow.StressPhaseMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace LengthGrowth.StressPhase

def flux (h k p:ℝ):=k^3*p/(amplitude h k p)^2
def defect (h k p:ℝ):=k^2*(5*(k^2/(2*amplitude h k p))^2-3)
def workTerm (h k p F:ℝ):=k^3/(amplitude h k p)^2*(1-2*(p/amplitude h k p)^2)*F
def lowTerm (h k p:ℝ):=3*h^4*k^2/(amplitude h k p)^2

theorem flux_derivative {h:ℝ} (hh:0<h) {k p:ℝ→ℝ} {u F:ℝ}
    (dk:HasDerivAt k (p u) u) (dp:HasDerivAt p (F-k u^3/2) u):
    HasDerivAt (fun x=>flux h (k x) (p x))
      (workTerm h (k u) (p u) F-lowTerm h (k u) (p u)-defect h (k u) (p u)) u := by
  let a:=amplitude h (k u) (p u)
  have za:0<a:=amplitude_pos hh _ _
  have d:=((dk.pow 3).mul dp).div ((amplitude_derivative hh dk dp).pow 2) (pow_ne_zero 2 za.ne')
  apply d.congr_deriv
  change ((3*k u^2*p u*p u+k u^3*(F-k u^3/2))*a^2-k u^3*p u*(2*a^1*(p u*F/a)))/(a^2)^2=
    k u^3/a^2*(1-2*(p u/a)^2)*F-3*h^4*k u^2/a^2-k u^2*(5*(k u^2/(2*a))^2-3)
  field_simp [za.ne']
  have eq:a^2=h^4+k u^4/4+p u^2:=amplitude_sq h _ _
  rw [eq]
  ring

theorem work_low_bounds {h:ℝ} (hh:0<h) (k p F:ℝ):
    |workTerm h k p F|≤(3/h)*|F| ∧ |lowTerm h k p|≤6*h^2 := by
  let a:=amplitude h k p
  have za:0<a:=amplitude_pos hh _ _
  have eq:a^2=h^4+k^4/4+p^2:=amplitude_sq h _ _
  have qh:h^2≤a:=by nlinarith [sq_nonneg h,sq_nonneg p,sq_nonneg (k^2)]
  have kp:k^2≤2*a:=by nlinarith [sq_nonneg h,sq_nonneg p,sq_nonneg (k^2),sq_nonneg (h^2)]
  have bp:(p/a)^2≤1:=by rw [div_pow];apply (div_le_one (sq_pos_of_pos za)).mpr;nlinarith [sq_nonneg (h^2),sq_nonneg (k^2)]
  have coeff:|1-2*(p/a)^2|≤1:=abs_le.mpr ⟨by linarith,by linarith [sq_nonneg (p/a)]⟩
  have cross:|k| * h≤3*a/2:=by nlinarith [sq_nonneg (|k|-h),sq_abs k]
  have bound:|k^3/a^2|≤3/h:=by
    rw [abs_div,abs_pow,abs_of_pos (sq_pos_of_pos za)]
    apply (div_le_div_iff₀ (sq_pos_of_pos za) hh).mpr
    calc
      |k|^3*h = k^2*(|k| * h) := by rw [pow_succ,sq_abs];ring
      _ ≤ (2*a)*(3*a/2) := mul_le_mul kp cross (mul_nonneg (abs_nonneg _) hh.le) (by positivity)
      _ ≤ _ := by nlinarith
  constructor
  · change |k^3/a^2*(1-2*(p/a)^2)*F|≤_
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul bound coeff (abs_nonneg _) (by positivity)).trans_eq (mul_one _)) (abs_nonneg _)
  · change |3*h^4*k^2/a^2|≤_
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (sq_pos_of_pos za)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr qh) (sq_nonneg h),mul_nonneg (sub_nonneg.mpr kp) (sq_nonneg (h^2)),mul_nonneg (mul_nonneg (sq_nonneg h) za.le) (sub_nonneg.mpr qh)]

end LengthGrowth.StressPhase
#print axioms LengthGrowth.StressPhase.flux_derivative
