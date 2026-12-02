import LengthGrowth.ActualFlow.StripTurnWindows

noncomputable section
open Set Complex MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

/-- Stress has a nonnegative projection onto the material unit tangent. -/
theorem rotated_stress_dot {z : ℂ} (uz : ‖z‖=1) (s : ℝ) :
    0≤(z*c.stress s).re*(z*c.tangent s).re+(z*c.stress s).im*(z*c.tangent s).im := by
  have id : (z*c.tangent s)*conj (z*c.stress s)=c.tangent s*conj (c.stress s) := by
    rw [map_mul]
    calc
      _=(z*conj z)*(c.tangent s*conj (c.stress s)) := by ring
      _=_ := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,uz];norm_num
  have stress := c.tangent_mul_star_stress s
  change c.tangent s*conj (c.stress s)=_ at stress
  have e:=congrArg Complex.re (id.trans stress)
  rw [show (c.curvature s:ℂ)^2/2=(↑(c.curvature s^2/2:ℝ):ℂ) by push_cast;ring] at e
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero] at e
  simp only [Complex.mul_re]
  nlinarith only [e,sq_nonneg (c.curvature s)]

/-- A signed continuous scalar records the horizontal direction of a cheap confined arc. -/
def stripDirection (z : ℂ) (s : ℝ) : ℝ := (z*c.stress s).re+(z*c.tangent s).re/200

theorem stripDirection_continuous (z : ℂ) : Continuous (c.stripDirection z) :=
  (Complex.continuous_re.comp (continuous_const.mul c.stress_continuous)).add
    ((Complex.continuous_re.comp (continuous_const.mul c.tangent_continuous)).div_const 200)

theorem stripDirection_ne_zero {a b s h : ℝ} (hs : s∈Icc a b) (room : 65536≤b-a)
    {z : ℂ} (uz : ‖z‖=1) (fit : ∀u∈Icc a b, |(z*c.curve u).im-h|≤1)
    (small : (∫v in a..b,c.force v^2)<(1:ℝ)/2^160) : c.stripDirection z s≠0 := by
  intro zero
  let S:=z*c.stress s
  let T:=z*c.tangent s
  have eq : S.re = -T.re/200 := by change S.re+T.re/200=0 at zero;linarith
  have se : |S.re|=|T.re|/200 := by rw [eq,abs_div,abs_neg];norm_num
  have ns : ‖S‖=‖c.stress s‖ := by simp only [S,norm_mul,uz,one_mul]
  have nt : ‖T‖=1 := by simp only [T,norm_mul,uz,c.tangent_unit,one_mul]
  have dot : 0≤S.re*T.re+S.im*T.im := c.rotated_stress_dot uz s
  rcases le_total ‖S‖ ((1:ℝ)/400) with low|hi
  · have v : |T.im|≤5/6 := c.local_strip_low_stress hs (by linarith) uz fit small (ns ▸ low)
    have x : |T.re|≤1/2 := by linarith only [se,(Complex.abs_re_le_norm S).trans low]
    have xx:=pow_le_pow_left₀ (abs_nonneg T.re) x 2
    have yy:=pow_le_pow_left₀ (abs_nonneg T.im) v 2
    have n:=Complex.normSq_eq_norm_sq T
    rw [Complex.normSq_apply,nt] at n
    rw [sq_abs] at xx yy
    nlinarith only [xx,yy,n]
  · have vert : |S.im|≤‖S‖/7 := by rw [ns];exact c.local_strip_high_stress hs room uz fit small (ns ▸ hi)
    have normle:=Complex.norm_le_abs_re_add_abs_im S
    have smallY : |S.im|≤|S.re|/6 := by linarith
    have v : |T.im|≤1 := (Complex.abs_im_le_norm T).trans nt.le
    have prod : S.im*T.im≤|S.im| := (le_abs_self _).trans (by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left v (abs_nonneg S.im))
    rw [eq] at dot
    have prod₁ : T.re^2/200≤|T.re|/1200 := by linarith only [prod,dot,smallY,se]
    have big : 1/6 < |T.re| := by linarith only [normle,vert,se,hi]
    have ap : 0 < |T.re| := by linarith
    nlinarith only [prod₁,sq_abs T.re,mul_pos ap (sub_pos.mpr big)]

/-- A complete turn is detected by the unit tangent image, with either orientation
and without assigning a winding number to an open arc. -/
def CoversTangentCircle (z : ℂ) (a b : ℝ) : Prop :=
  ∀w : ℂ, ‖w‖=1 → ∃s∈Icc a b,z*c.tangent s=w

theorem long_turn_strip_cost {a b h : ℝ} (room : 65536≤b-a)
    {z : ℂ} (uz : ‖z‖=1) (fit : ∀u∈Icc a b, |(z*c.curve u).im-h|≤1)
    (turn : c.CoversTangentCircle z a b) :
    (1:ℝ)/2^160≤∫u in a..b,c.force u^2 := by
  by_contra! small
  obtain ⟨p,hp,ep⟩:=turn 1 (by simp)
  obtain ⟨q,hq,eq⟩:=turn (-1) (by simp)
  have dp:=c.rotated_stress_dot uz p
  have dq:=c.rotated_stress_dot uz q
  rw [ep] at dp
  rw [eq] at dq
  simp at dp dq
  have pos : 0<c.stripDirection z p := by unfold stripDirection;rw [ep];simp;linarith
  have neg : c.stripDirection z q<0 := by unfold stripDirection;rw [eq];simp;linarith
  rcases le_total p q with le|le
  · obtain ⟨s,hs,e⟩:=intermediate_value_Icc' le (c.stripDirection_continuous z).continuousOn
      (show 0∈Icc (c.stripDirection z q) (c.stripDirection z p) from ⟨neg.le,pos.le⟩)
    exact c.stripDirection_ne_zero ⟨hp.1.trans hs.1,hs.2.trans hq.2⟩ room uz fit small e
  · obtain ⟨s,hs,e⟩:=intermediate_value_Icc le (c.stripDirection_continuous z).continuousOn
      (show 0∈Icc (c.stripDirection z q) (c.stripDirection z p) from ⟨neg.le,pos.le⟩)
    exact c.stripDirection_ne_zero ⟨hq.1.trans hs.1,hs.2.trans hp.2⟩ room uz fit small e

end LengthGrowth.ClosedFrenetCurve
