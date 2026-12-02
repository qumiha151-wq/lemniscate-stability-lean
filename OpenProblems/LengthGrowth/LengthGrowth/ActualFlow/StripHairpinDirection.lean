import LengthGrowth.ActualFlow.StripTurnDirection

noncomputable section
open Set MeasureTheory Complex
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

private theorem cheap_long_strip_positive_direction {a b s h : ℝ} (hs : s∈Icc a b)
    (room : 65536≤b-a) {z : ℂ} (uz : ‖z‖=1)
    (fit : ∀u∈Icc a b, |(z*c.curve u).im-h|≤1) (small : (∫v in a..b,c.force v^2)<(1:ℝ)/2^160)
    (right : (1:ℝ)/2≤(z*c.tangent s).re) : 0<c.stripDirection z s := by
  by_contra! bad
  have ne:=c.stripDirection_ne_zero hs room uz fit small
  have strict:=lt_of_le_of_ne bad ne
  let S:=z*c.stress s
  let T:=z*c.tangent s
  change S.re+T.re/200<0 at strict
  change (1:ℝ)/2≤T.re at right
  have ns : ‖S‖=‖c.stress s‖ := by simp only [S,norm_mul,uz,one_mul]
  have sx : S.re< -(1:ℝ)/400 := by linarith
  have hi : 1/400≤‖S‖ := by
    have h:=Complex.abs_re_le_norm S
    rw [abs_of_neg (by linarith : S.re<0)] at h
    linarith
  have vert : |S.im|≤‖S‖/7 := by rw [ns];exact c.local_strip_high_stress hs room uz fit small (ns ▸ hi)
  have normle:=Complex.norm_le_abs_re_add_abs_im S
  rw [abs_of_neg (by linarith : S.re<0)] at normle
  have y : |S.im|≤ -S.re/6 := by linarith
  have ey : |T.im|≤1 := by
    apply (Complex.abs_im_le_norm T).trans
    simp only [T,norm_mul,uz,c.tangent_unit,one_mul,le_rfl]
  have yy : S.im*T.im≤|S.im| := (le_abs_self _).trans (by
    rw [abs_mul];simpa using mul_le_mul_of_nonneg_left ey (abs_nonneg S.im))
  have dot : 0≤S.re*T.re+S.im*T.im := c.rotated_stress_dot uz s
  have tx:=mul_le_mul_of_nonpos_left right (by linarith : S.re≤0)
  linarith

/-- A sufficiently long confined arc pays a local force cost as soon as it
has two tangents with substantial opposite projections along the strip. -/
theorem opposed_tangents_strip_cost {a b p q h : ℝ} (hp : p∈Icc a b) (hq : q∈Icc a b)
    (room : 65536≤b-a) {z : ℂ} (uz : ‖z‖=1)
    (fit : ∀u∈Icc a b, |(z*c.curve u).im-h|≤1)
    (right : (1:ℝ)/2≤(z*c.tangent p).re) (left : (z*c.tangent q).re≤ -(1:ℝ)/2) :
    (1:ℝ)/2^160≤∫u in a..b,c.force u^2 := by
  by_contra! cheap
  have pos:=c.cheap_long_strip_positive_direction hp room uz fit cheap right
  have flip (u:ℝ) (hu:u∈Icc a b) : |(-z*c.curve u).im-(-h)|≤1 := by
    rw [neg_mul,Complex.neg_im,show -(z*c.curve u).im-(-h) = -((z*c.curve u).im-h) by ring,abs_neg]
    exact fit u hu
  have opp:=c.cheap_long_strip_positive_direction hq room (by simpa using uz : ‖-z‖=1) flip cheap
    (by rw [neg_mul,Complex.neg_re];linarith : (1:ℝ)/2≤(-z*c.tangent q).re)
  have neg : c.stripDirection z q<0 := by
    unfold stripDirection at opp ⊢
    simp only [neg_mul,Complex.neg_re] at opp
    linarith
  rcases le_total p q with le|le
  · obtain ⟨s,hs,e⟩:=intermediate_value_Icc' le (c.stripDirection_continuous z).continuousOn
      (show 0∈Icc (c.stripDirection z q) (c.stripDirection z p) from ⟨neg.le,pos.le⟩)
    exact c.stripDirection_ne_zero ⟨hp.1.trans hs.1,hs.2.trans hq.2⟩ room uz fit cheap e
  · obtain ⟨s,hs,e⟩:=intermediate_value_Icc le (c.stripDirection_continuous z).continuousOn
      (show 0∈Icc (c.stripDirection z q) (c.stripDirection z p) from ⟨neg.le,pos.le⟩)
    exact c.stripDirection_ne_zero ⟨hq.1.trans hs.1,hs.2.trans hp.2⟩ room uz fit cheap e

end LengthGrowth.ClosedFrenetCurve
#print axioms LengthGrowth.ClosedFrenetCurve.opposed_tangents_strip_cost
