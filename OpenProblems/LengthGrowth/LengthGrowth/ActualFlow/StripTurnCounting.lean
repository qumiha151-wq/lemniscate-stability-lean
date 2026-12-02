import LengthGrowth.ActualFlow.StripTurnDirection

noncomputable section
open Set Complex MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem short_strip_turn_small_stress {a b : ℝ} (room : b-a≤65536)
    {z : ℂ} (uz : ‖z‖=1) (turn : c.CoversTangentCircle z a b)
    (cheap : (∫v in a..b,c.force v^2)<(1:ℝ)/2^160) :
    ∀p∈Icc a b, ‖c.stress p‖≤(1:ℝ)/400 := by
  intro p hp
  by_contra! high
  let S:=z*c.stress p
  have ns : ‖S‖=‖c.stress p‖ := by simp only [S,norm_mul,uz,one_mul]
  have npos : 0<‖S‖ := by rw [ns];linarith
  have cn : (‖S‖:ℂ)≠0 := by exact_mod_cast npos.ne'
  obtain ⟨q,hq,eq⟩:=turn (-S/(‖S‖:ℂ)) (by rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos npos,div_self npos.ne'])
  let T:=z*c.tangent q
  let V:=z*c.stress q
  have ut : ‖T‖=1 := by simp only [T,norm_mul,uz,c.tangent_unit,one_mul]
  have identity : S=-(‖S‖:ℂ)*T := by
    change T = -S/(‖S‖:ℂ) at eq
    have x:=(eq_div_iff cn).mp eq
    linear_combination x
  have normT:=Complex.normSq_eq_norm_sq T
  rw [Complex.normSq_apply,ut] at normT
  have frozen : S.re*T.re+S.im*T.im = -‖S‖ := by
    have equalitys:=congrArg Complex.re identity
    have equalityt:=congrArg Complex.im identity
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero,add_zero] at equalitys equalityt
    rw [equalitys,equalityt]
    nlinarith only [congrArg (fun x:ℝ=> -‖S‖*x) normT]
  have nv : ‖V-S‖≤(1:ℝ)/2^30 := by
    change ‖z*c.stress q-z*c.stress p‖≤_
    rw [←mul_sub,norm_mul,uz,one_mul]
    exact c.local_strip_stress_near hp hq
      (abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩) cheap
  have derr := Complex.abs_re_le_norm (T*conj (V-S))
  rw [norm_mul,ut,one_mul,Complex.norm_conj] at derr
  have bound := (le_abs_self _).trans (derr.trans nv)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im] at bound
  have dot : 0≤V.re*T.re+V.im*T.im := c.rotated_stress_dot uz q
  nlinarith only [bound,frozen,dot,ns,high]

/-- Every arc whose tangent image contains the unit circle has an absolute
dissipation cost in a strip of unit half-width. Neither end is constrained. -/
theorem local_full_turn_strip_cost {a b h : ℝ} {z : ℂ} (uz : ‖z‖=1)
    (fit : ∀u∈Icc a b, |(z*c.curve u).im-h|≤1) (turn : c.CoversTangentCircle z a b) :
    (1:ℝ)/2^160≤∫u in a..b,c.force u^2 := by
  rcases le_total 65536 (b-a) with large|short
  · exact c.long_turn_strip_cost large uz fit turn
  by_contra! cheap
  have low:=c.short_strip_turn_small_stress short uz turn cheap
  by_cases len : 4≤b-a
  · obtain ⟨p,hp,e⟩:=turn I Complex.norm_I
    have vert:=c.local_strip_low_stress hp len uz fit cheap (low p hp)
    rw [e] at vert
    norm_num at vert
  · obtain ⟨p,hp,ep⟩:=turn 1 (by simp)
    obtain ⟨q,hq,eq⟩:=turn (-1) (by simp)
    have cap s (hs : s∈Icc a b) : |c.curvature s|≤1/12 := by
      by_contra! bad
      nlinarith only [c.curvature_sq_le_stress s,low s hs,sq_abs (c.curvature s),
        sq_nonneg (|c.curvature s|-1/12),bad]
    have td : ‖c.tangent p-c.tangent q‖≤(b-a)*(1/12) := by
      rcases le_total p q with le|le
      · rw [norm_sub_rev]
        exact (c.arc_tangent_variation le (fun r hr=>cap r ⟨hp.1.trans hr.1,hr.2.trans hq.2⟩)).trans
          (mul_le_mul_of_nonneg_right (by linarith [hp.1,hq.2]) (by norm_num))
      · exact (c.arc_tangent_variation le (fun r hr=>cap r ⟨hq.1.trans hr.1,hr.2.trans hp.2⟩)).trans
          (mul_le_mul_of_nonneg_right (by linarith [hq.1,hp.2]) (by norm_num))
    have diam : ‖c.tangent p-c.tangent q‖=2 := by
      calc
        _=‖z*(c.tangent p-c.tangent q)‖ := by rw [norm_mul,uz,one_mul]
        _=2 := by rw [mul_sub,ep,eq];norm_num
    linarith

/-- Each tangent-circle traversal in an arclength partition costs independently,
even if the signed turning numbers cancel. -/
theorem counting_strip_turn_cost (p : ℕ→ℝ) (mono : Monotone p) (n : ℕ)
    {h : ℝ} {z : ℂ} (uz : ‖z‖=1)
    (fit : ∀s∈Icc (p 0) (p n),|(z*c.curve s).im-h|≤1)
    (covers : ∀i<n,c.CoversTangentCircle z (p i) (p (i+1))) :
    n*((1:ℝ)/2^160)≤∫u in p 0..p n,c.force u^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have early:=ih (fun s hs=>fit s ⟨hs.1,hs.2.trans (mono (Nat.le_succ n))⟩)
      (fun i hi=>covers i (hi.trans (Nat.lt_succ_self n)))
    have last:=c.local_full_turn_strip_cost uz
      (fun s (hs:s∈Icc (p n) (p (n+1)))=>fit s ⟨(mono (Nat.zero_le n)).trans hs.1,hs.2⟩)
      (covers n (Nat.lt_succ_self n))
    have eq:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((c.force_continuous.pow 2).intervalIntegrable (p 0) (p n))
      ((c.force_continuous.pow 2).intervalIntegrable (p n) (p (n+1)))
    simp only [Pi.pow_apply] at eq
    push_cast
    linarith only [early,last,eq]

end LengthGrowth.ClosedFrenetCurve
