import LengthGrowth.ActualFlow.RadialCanonicalClock

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RadialWiener.Coefficients

def fromAge (R s:ℝ):=R^4*(Real.exp (2*s)-1)/2
def scaleAtAge (R s:ℝ):=R*Real.exp (s/2)

@[simp] theorem fromAge_zero (R:ℝ):fromAge R 0=0:=by simp [fromAge]
@[simp] theorem scaleAtAge_zero (R:ℝ):scaleAtAge R 0=R:=by simp [scaleAtAge]
theorem fromAge_smooth (R:ℝ):ContDiff ℝ ∞ (fromAge R):=by unfold fromAge;fun_prop
theorem scaleAtAge_smooth (R:ℝ):ContDiff ℝ ∞ (scaleAtAge R):=by unfold scaleAtAge;fun_prop
theorem scaleAtAge_pos {R:ℝ} (hr:0<R) (s:ℝ):0<scaleAtAge R s:=mul_pos hr (Real.exp_pos _)
theorem fromAge_strict {R:ℝ} (hr:0<R):StrictMono (fromAge R):=by
  intro a b h
  unfold fromAge
  have ee:=Real.exp_lt_exp.mpr (show 2*a<2*b by linarith)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right ee 1) (by positivity)) (by norm_num)
theorem age_fromAge {R:ℝ} (hr:0<R) (s:ℝ) : age R (fromAge R s)=s:=by
  unfold age
  rw [show 1+2/R^4*fromAge R s=Real.exp (2*s) by unfold fromAge;field_simp [hr.ne'];ring,Real.log_exp]
  ring
theorem fromAge_age {R t:ℝ} (hr:0<R) (ht:0≤t) : fromAge R (age R t)=t:=by
  have arg : 0<1+(2/R^4)*t := by positivity
  unfold fromAge age
  rw [show 2*(Real.log (1+2/R^4*t)/2)=Real.log (1+2/R^4*t) by ring,Real.exp_log arg]
  field_simp [hr.ne']
  ring
theorem age_lt_age {R t s:ℝ} (hr:0<R) (ht:0≤t) (hs:0≤s) : age R t<age R s ↔ t<s := by
  rw [←(fromAge_strict hr).lt_iff_lt,fromAge_age hr ht,fromAge_age hr hs]
theorem age_pos {R t:ℝ} (hr:0<R) (ht:0<t):0<age R t:=by
  simpa only [age_zero] using (age_lt_age hr (t:=0) le_rfl ht.le).mpr ht
theorem fromAge_pos {R s:ℝ} (hr:0<R) (hs:0<s):0<fromAge R s:=by
  simpa only [fromAge_zero] using fromAge_strict hr hs

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.fromAge_age
