import LengthGrowth.ActualFlow.StripFifthPower
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Complex MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

/-- Small squared force on an arc controls the force integral and the stress
oscillation on each of its bounded subintervals, without charging its complement. -/
theorem local_strip_force_bound {a b p q : ℝ} (ap : a≤p) (pq : p≤q) (qb : q≤b)
    (width : q-p≤131072) (small : (∫u in a..b,c.force u^2)<(1:ℝ)/2^160) :
    (∫u in p..q, |c.force u|)≤(1:ℝ)/2^30 ∧
      ‖c.stress q-c.stress p‖≤(1:ℝ)/2^30 := by
  have cs := LengthGrowth.interval_integral_mul_sq_le (f:=fun _ : ℝ=>(1:ℝ))
    continuous_const c.force_continuous.abs pq
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,sq_abs] at cs
  have sub := intervalIntegral.integral_mono_interval (μ:=volume) ap pq qb
    (Filter.Eventually.of_forall (fun u=>sq_nonneg (c.force u)))
    ((c.force_continuous.pow 2).intervalIntegrable a b)
  have nn := intervalIntegral.integral_nonneg (μ:=volume) pq (fun u _=>sq_nonneg (c.force u))
  have bound := (mul_le_mul_of_nonneg_right width nn).trans
    (mul_le_mul_of_nonneg_left (sub.trans small.le) (by norm_num : 0≤(131072:ℝ)))
  have h : (∫u in p..q,|c.force u|)≤(1:ℝ)/2^30 := by
    by_contra! no
    have big:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2^30) no.le 2
    linarith only [cs,bound,big]
  exact ⟨h,(c.stress_diff_le_arc pq).trans h⟩

theorem local_strip_stress_near {a b s u : ℝ}
    (hs : s∈Icc a b) (hu : u∈Icc a b) (dist : |s-u|≤131072)
    (small : (∫v in a..b,c.force v^2)<(1:ℝ)/2^160) :
    ‖c.stress u-c.stress s‖≤(1:ℝ)/2^30 := by
  obtain ⟨d₁,d₂⟩ := abs_le.mp dist
  rcases le_total s u with le|le
  · exact (c.local_strip_force_bound hs.1 le hu.2 (by linarith) small).2
  · rw [norm_sub_rev]
    exact (c.local_strip_force_bound hu.1 le hs.2 d₂ small).2

/-- An observation block of the required size around any point of the interval. -/
theorem fitting_strip_window {a b s B : ℝ} (hs : s∈Icc a b) (bp : 0≤B)
    (room : B≤b-a) : ∃p, a≤p ∧ p+B≤b ∧ s∈Icc p (p+B) := by
  by_cases h : s+B≤b
  · exact ⟨s,hs.1,h,le_rfl,by linarith⟩
  · exact ⟨b-B,by linarith,by linarith,by linarith,by linarith [hs.2]⟩

/-- Large stress in a long confined arc is almost horizontal. -/
theorem local_strip_high_stress {a b s h : ℝ} (hs : s∈Icc a b) (room : 65536≤b-a)
    {z : ℂ} (uz : ‖z‖=1) (fit : ∀u∈Icc a b, |(z*c.curve u).im-h|≤1)
    (small : (∫v in a..b,c.force v^2)<(1:ℝ)/2^160)
    (high : (1:ℝ)/400≤‖c.stress s‖) :
    |(z*c.stress s).im|≤‖c.stress s‖/7 := by
  obtain ⟨p,ap,pe,sp⟩ := fitting_strip_window hs (by norm_num : (0:ℝ)≤65536) room
  let S:=c.stress s
  let m:=Real.sqrt ‖S‖
  have ns : ‖S‖=m^2 := (Real.sq_sqrt (norm_nonneg _)).symm
  have mp : 0<m := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) high)
  have size : 1≤20*m := by
    by_contra! nope
    have sq := mul_self_lt_mul_self (mul_nonneg (by norm_num : (0:ℝ)≤20) mp.le) nope
    change (1:ℝ)/400≤‖S‖ at high
    nlinarith only [sq,ns,high]
  have cost : (1:ℝ)/2^30 ≤ m^2/4096 := by change (1:ℝ)/400≤‖S‖ at high; linarith
  have near u (hu : u∈Icc p (p+65536)) : ‖c.stress u-S‖≤m^2/4096 := by
    exact (c.local_strip_stress_near hs ⟨ap.trans hu.1,hu.2.trans pe⟩
      (abs_le.mpr ⟨by linarith [hu.2,sp.1],by linarith [hu.1,sp.2]⟩) small).trans cost
  have f := (c.local_strip_force_bound ap (show p≤p+65536 by linarith) pe (by linarith) small).1
  obtain ⟨q,ql,err⟩ := c.strip_drift_chord mp size ns near (f.trans cost)
  have sub : ‖z*((c.curve (p+65536)-c.curve p)- (q:ℂ)*(S/(m^2:ℂ)))‖≤256 := by
    rw [norm_mul,uz,one_mul]; exact err
  have ih := (Complex.abs_im_le_norm _).trans sub
  have endpoints := sub_le_sub (abs_le.mp (fit (p+65536) ⟨by linarith,pe⟩)).2
    (abs_le.mp (fit p ⟨ap,by linarith⟩)).1
  have endpoints' := sub_le_sub (abs_le.mp (fit p ⟨ap,by linarith⟩)).2
    (abs_le.mp (fit (p+65536) ⟨by linarith,pe⟩)).1
  have eq : (z*((c.curve (p+65536)-c.curve p)-(q:ℂ)*(S/(m^2:ℂ)))).im =
      (z*c.curve (p+65536)).im-(z*c.curve p).im-q*(z*S).im/m^2 := by
    rw [show z*((c.curve (p+65536)-c.curve p)-(q:ℂ)*(S/(m^2:ℂ)))=
      (z*c.curve (p+65536)-z*c.curve p)-(q:ℂ)*(z*S)/((m^2:ℝ):ℂ) by push_cast;ring]
    simp only [Complex.sub_im,Complex.div_ofReal_im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,add_zero]
  rw [eq] at ih
  obtain ⟨l,r⟩:=abs_le.mp ih
  have e1 : q*(z*S).im/m^2≤258 := by linarith
  have e2 : -(258:ℝ)≤q*(z*S).im/m^2 := by linarith
  have r1 := (div_le_iff₀ (sq_pos_of_pos mp)).mp e1
  have l1 := (le_div_iff₀ (sq_pos_of_pos mp)).mp e2
  change |(z*S).im|≤‖S‖/7
  rw [ns]
  apply abs_le.mpr
  constructor
  · by_contra! bad
    have boost:=mul_le_mul_of_nonneg_left ql (by linarith [sq_nonneg m] : 0≤-(z*S).im)
    nlinarith only [bad,boost,l1]
  · by_contra! bad
    have boost:=mul_le_mul_of_nonneg_left ql (by linarith [sq_nonneg m] : 0≤(z*S).im)
    nlinarith only [bad,boost,r1]

/-- Bounded curvature controls the discrepancy of any two material unit tangents. -/
theorem arc_tangent_variation {a b M : ℝ} (ab:a≤b)
    (cap : ∀u∈Icc a b,|c.curvature u|≤M) :
    ‖c.tangent b-c.tangent a‖≤(b-a)*M := by
  let f:=fun u=>(c.curvature u:ℂ)*c.normal u
  have cont : Continuous f := (Complex.continuous_ofReal.comp c.curvature_continuous).mul
    (continuous_const.mul c.tangent_continuous)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun u _=>c.tangent_deriv u) (cont.intervalIntegrable a b)
  change (∫u in a..b, f u)=c.tangent b-c.tangent a at ft
  rw [←ft]
  have nm := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=f) ab
  have major := intervalIntegral.integral_mono_on (μ:=volume) ab (cont.norm.intervalIntegrable a b)
    (intervalIntegrable_const (a:=a) (b:=b) (c:=M)) (fun u hu=>by
      simpa [f,norm_mul,c.normal_unit,Real.norm_eq_abs] using cap u hu)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using nm.trans major

/-- At low stress a confined arc cannot support a nearly vertical tangent. -/
theorem local_strip_low_stress {a b s h : ℝ} (hs : s∈Icc a b) (room : 4≤b-a)
    {z : ℂ} (uz : ‖z‖=1) (fit : ∀u∈Icc a b, |(z*c.curve u).im-h|≤1)
    (small : (∫v in a..b,c.force v^2)<(1:ℝ)/2^160)
    (low : ‖c.stress s‖≤(1:ℝ)/400) : |(z*c.tangent s).im|≤5/6 := by
  obtain ⟨p,ap,pe,sp⟩:=fitting_strip_window hs (by norm_num : (0:ℝ)≤4) room
  have cap u (hu : u∈Icc p (p+4)) : |c.curvature u|≤1/12 := by
    have e:=c.local_strip_stress_near hs ⟨ap.trans hu.1,hu.2.trans pe⟩
      (abs_le.mpr ⟨by linarith [hu.2,sp.1],by linarith [hu.1,sp.2]⟩) small
    have bd:=(norm_sub_norm_le (c.stress u) (c.stress s)).trans e
    by_contra! bad
    nlinarith only [bad,bd,low,c.curvature_sq_le_stress u,sq_abs (c.curvature u),
      sq_nonneg (|c.curvature u|-1/12)]
  let f := fun u=>(z*c.curve u).im
  let v := fun u=>(z*c.tangent u).im
  have df u : HasDerivAt f (v u) u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u ((c.curve_deriv u).const_mul z)
  obtain ⟨u,hu,e⟩:=exists_hasDerivAt_eq_slope f v (show p<p+4 by linarith)
    (continuous_iff_continuousAt.mpr (fun u=>(df u).continuousAt)).continuousOn (fun u _=>df u)
  have uv : |v u|≤1/2 := by
    rw [e,show p+4-p=4 by ring,abs_div]
    have d : |(4:ℝ)|=4 := abs_of_pos (by norm_num)
    rw [d,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    have fp:=abs_le.mp (fit p ⟨ap,by linarith⟩)
    have fq:=abs_le.mp (fit (p+4) ⟨by linarith,pe⟩)
    change |(z*c.curve (p+4)).im-(z*c.curve p).im|≤1/2*4
    exact abs_le.mpr ⟨by linarith [fp.2,fq.1],by linarith [fp.1,fq.2]⟩
  have td : ‖c.tangent s-c.tangent u‖≤4*(1/12:ℝ) := by
    rcases le_total u s with su|su
    · exact (c.arc_tangent_variation su (fun r hr=> cap r ⟨hu.1.le.trans hr.1,hr.2.trans sp.2⟩)).trans
        (mul_le_mul_of_nonneg_right (by linarith [sp.2,hu.1]) (by norm_num))
    · rw [norm_sub_rev]
      exact (c.arc_tangent_variation su (fun r hr=>cap r ⟨sp.1.trans hr.1,hr.2.trans hu.2.le⟩)).trans
        (mul_le_mul_of_nonneg_right (by linarith [sp.1,hu.2]) (by norm_num))
  have hdiff := (Complex.abs_im_le_norm (z*(c.tangent s-c.tangent u))).trans
    (show ‖z*(c.tangent s-c.tangent u)‖≤4*(1/12:ℝ) by rw [norm_mul,uz,one_mul]; exact td)
  rw [mul_sub,Complex.sub_im] at hdiff
  have tri := abs_add_le ((z*c.tangent s).im-(z*c.tangent u).im) ((z*c.tangent u).im)
  rw [sub_add_cancel] at tri
  change |(z*c.tangent u).im|≤1/2 at uv
  linarith

end LengthGrowth.ClosedFrenetCurve
