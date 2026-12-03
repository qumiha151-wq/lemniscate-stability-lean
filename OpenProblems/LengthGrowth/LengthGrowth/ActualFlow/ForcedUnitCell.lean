import LengthGrowth.ActualFlow.LocalIndexEstimates
import LengthGrowth.IntervalOscillation
import LengthGrowth.IntervalL2

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow.RectangularSpectrum

private theorem small_quarter {z : ℝ → ℝ} (cz : Continuous z) {a b : ℝ}
    (ha : 0≤a) (hb : b≤1) (len : b-a=1/4) :
    ∃s∈Icc a b, |z s|≤2*Real.sqrt (∫t in (0:ℝ)..1,(z t)^2) := by
  have ab : a≤b := by linarith
  obtain ⟨s,hs,lo⟩:=isCompact_Icc.exists_isMinOn ⟨a,le_rfl,ab⟩ cz.abs.continuousOn
  have lb:=intervalIntegral.integral_mono_on (μ:=volume) ab (continuous_const.intervalIntegrable a b)
    ((cz.pow 2).intervalIntegrable _ _) (f:=fun _=>|z s|^2) (g:=fun t=>(z t)^2)
    (fun t ht=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (isMinOn_iff.mp lo t ht) 2)
  rw [intervalIntegral.integral_const,smul_eq_mul,len] at lb
  have upper:=intervalIntegral.integral_mono_interval (μ:=volume) ha ab hb
    (Filter.Eventually.of_forall (fun t=>sq_nonneg (z t))) ((cz.pow 2).intervalIntegrable _ _)
  have pos:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (fun t=>sq_nonneg (z t))
  exact ⟨s,hs,by nlinarith [lb.trans upper,Real.sq_sqrt pos,Real.sqrt_nonneg (∫t in (0:ℝ)..1,(z t)^2)]⟩

/-- The small cell condition bounds the amplitude of the actual forced curvature
oscillator. It includes the two averaging anchors and control of the nonlinear source. -/
theorem forced_unit_curvature {z j f : ℝ → ℝ}
    (dz : ∀s,HasDerivAt z (j s) s) (dj : ∀s,HasDerivAt j (f s-(z s)^3/2) s)
    (cf : Continuous f)
    (small : (∫s in (0:ℝ)..1,(z s)^2)+(∫s in (0:ℝ)..1,(f s)^2)≤1/4096) :
    ∀s∈Icc (0:ℝ) 1,|z s|≤1/2 := by
  let A:=∫s in (0:ℝ)..1,(z s)^2
  let B:=∫s in (0:ℝ)..1,(f s)^2
  let domain:=Icc (0:ℝ) 1
  have zc : Continuous z:=continuous_iff_continuousAt.mpr (fun s=>(dz s).continuousAt)
  have ab : (0:ℝ)≤1:=by norm_num
  have A0 : 0≤A:=intervalIntegral.integral_nonneg_of_forall ab (fun s=>sq_nonneg (z s))
  have B0 : 0≤B:=intervalIntegral.integral_nonneg_of_forall ab (fun s=>sq_nonneg (f s))
  change A+B≤1/4096 at small
  obtain ⟨l,hl,zl⟩:=small_quarter zc (a:=0) (b:=1/4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r,hr,zr⟩:=small_quarter zc (a:=3/4) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u,hu,up⟩:=isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,ab⟩ zc.abs.continuousOn
  let M:=|z u|
  have M0 : 0≤M:=abs_nonneg _
  have Mbound (s) (hs : s∈domain) : |z s|≤M := isMaxOn_iff.mp up s hs
  have qcont : Continuous (fun s=>f s-z s^3/2) := by fun_prop
  have bound (s) (hs : s∈domain) : ‖f s-(z s)^3/2‖≤|f s|+(M/2)*(z s)^2 := by
    change |f s-(z s)^3/2|≤_
    apply (abs_sub _ _).trans
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh:=mul_le_mul_of_nonneg_right (Mbound s hs) (sq_nonneg (|z s|))
    rw [sq_abs] at hh
    nlinarith [show |z s|^3=|z s| * (z s)^2 by rw [←sq_abs (z s)];ring]
  have intbound:=intervalIntegral.integral_mono_on (μ:=volume) ab (qcont.norm.intervalIntegrable _ _)
    ((cf.abs.add ((zc.pow 2).const_mul (M/2))).intervalIntegrable _ _) bound
  change _ ≤ ∫s in (0:ℝ)..1, |f s|+M/2*(z s)^2 at intbound
  rw [intervalIntegral.integral_add (f:=fun s=>|f s|) (g:=fun s=>M/2*(z s)^2)
    (cf.abs.intervalIntegrable _ _) (((zc.pow 2).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at intbound
  have l1:=LengthGrowth.interval_integral_abs_mul_le (f:=f) (g:=fun _=>1) cf continuous_const ab
  simp only [mul_one,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    Real.sqrt_one] at l1
  have var (s) (hs : s∈domain) (t) (ht : t∈domain) : |j s-j t|≤Real.sqrt B+A*M/2 := by
    have b:=LengthGrowth.interval_oscillation_le dj qcont hs ht
    change |j s-j t|≤_ at b
    change (∫s in (0:ℝ)..1,|f s|)≤Real.sqrt B at l1
    change _ ≤ (∫s in (0:ℝ)..1,|f s|)+M/2*A at intbound
    linarith [b.trans intbound]
  have atMax:=unit_interval_amplitude (fun s _=>dz s) hl hr zl zr
    (show 0≤Real.sqrt B+A*M/2 by positivity) var u hu
  have a : Real.sqrt A≤1/64 := by nlinarith [Real.sq_sqrt A0]
  have b : Real.sqrt B≤1/64 := by nlinarith [Real.sq_sqrt B0]
  have final := small_interval_absorption M0 (show A≤1 by linarith) a b
    (show M≤10*Real.sqrt A+Real.sqrt B+A*M/2 by linarith)
  exact fun s hs=>(Mbound s hs).trans final

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.forced_unit_curvature
