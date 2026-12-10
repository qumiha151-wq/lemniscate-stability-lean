import SolitonClassification.LeastBendingGeometry

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

/-- Squared curvature on the parts that turn against the preferred
orientation, with an ordered middle arc and its complement. -/
def opposedBending (P x y d:ℝ) (k:ℝ→ℝ) : ℝ :=
  (∫s in (0:ℝ)..x,(max (d*k s) 0)^2)+(∫s in x..y,(min (d*k s) 0)^2)+
    (∫s in y..P,(max (d*k s) 0)^2)

private theorem opposite_sq (t v:ℝ) (hv:0≤v) :
    (max t 0)^2≤(t+v)^2 ∧ (min t 0)^2≤(t-v)^2 := by
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,min_eq_left h,zero_pow (by decide : 2≠0)]
    exact ⟨sq_nonneg _,by nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hv,sq_nonneg v]⟩
  · rw [max_eq_left h,min_eq_right h,zero_pow (by decide : 2≠0)]
    exact ⟨by nlinarith only [mul_nonneg h hv,sq_nonneg v],sq_nonneg _⟩

theorem opposedBending_le {P x y d A:ℝ} (hx:0≤x) (xy:x≤y) (hy:y≤P)
    (hd:d=1 ∨ d= -1) (hA:0≤A) {k w:ℝ→ℝ} (ck:Continuous k) (cw:Continuous w) (hw:∀s,0≤w s) :
    opposedBending P x y d k ≤ twoArcDefect P x y (d*A) k w := by
  have d2:d^2=1:=hd.elim (fun h=>by rw [h];norm_num) (fun h=>by rw [h];norm_num)
  have cmax:Continuous (fun s=>(max (d*k s) 0)^2) := ((continuous_const.mul ck).max continuous_const).pow 2
  have cmin:Continuous (fun s=>(min (d*k s) 0)^2) := ((continuous_const.mul ck).min continuous_const).pow 2
  have plus:Continuous (fun s=>(k s+d*A*w s)^2) := (ck.add (continuous_const.mul cw)).pow 2
  have minus:Continuous (fun s=>(k s-d*A*w s)^2) := (ck.sub (continuous_const.mul cw)).pow 2
  have a (s:ℝ) : (d*k s+A*w s)^2=(k s+d*A*w s)^2 := by
    linear_combination (k s^2-(A*w s)^2)*(d2)
  have b (s:ℝ) : (d*k s-A*w s)^2=(k s-d*A*w s)^2 := by
    linear_combination (k s^2-(A*w s)^2)*(d2)
  have outer (l r:ℝ) (h:l≤r) :
      (∫s in l..r,(max (d*k s) 0)^2)≤∫s in l..r,(k s+d*A*w s)^2 :=
    intervalIntegral.integral_mono_on h (cmax.intervalIntegrable ..) (plus.intervalIntegrable ..)
      (fun s _=>(opposite_sq (d*k s) _ (mul_nonneg hA (hw s))).1.trans_eq (a s))
  have inner :
      (∫s in x..y,(min (d*k s) 0)^2)≤∫s in x..y,(k s-d*A*w s)^2 :=
    intervalIntegral.integral_mono_on xy (cmin.intervalIntegrable ..) (minus.intervalIntegrable ..)
      (fun s _=>(opposite_sq (d*k s) _ (mul_nonneg hA (hw s))).2.trans_eq (b s))
  exact add_le_add (add_le_add (outer _ _ hx) inner) (outer _ _ hy)

theorem signed_bending_leakage (c:ClosedFrenetCurve)
    (zero:(∫s in 0..c.period,c.curvature s)=0) (cap:2*c.energy*c.period≤36*Real.pi) :
    ∃ m a x y d:ℝ, Real.pi/2<a ∧ a<Real.pi ∧ x∈Icc 0 c.period ∧ y∈Icc 0 c.period ∧ x≤y ∧
      (d=1 ∨ d= -1) ∧ (∫s in 0..x,c.curvature s)-m= -d*a ∧
      (∫s in 0..y,c.curvature s)-m=d*a ∧
      (∀s∈Icc 0 c.period, |(∫z in 0..s,c.curvature z)-m|≤a) ∧
      c.period*opposedBending c.period x y d c.curvature < (2*c.energy*c.period)/100 := by
  obtain ⟨m,a,x,y,d,ha,hπ,hx,hy,xy,hd,fl,fr,range,_,err⟩:=c.signed_bending_approximation zero cap
  refine ⟨m,a,x,y,d,ha,hπ,hx,hy,xy,hd,fl,fr,range,?_⟩
  have an:0≤a:=by linarith [Real.pi_pos]
  have act:0≤zeroTurnAction a:=intervalIntegral.integral_nonneg an (fun s _=>Real.sqrt_nonneg _)
  have cn:0< -Real.cos a:=neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt ha (by linarith [Real.pi_pos]))
  let A:=4*zeroTurnAction a/(c.period*(-Real.cos a))
  have pos:0≤A:=div_nonneg (mul_nonneg (by norm_num) act) (mul_pos c.period_pos cn).le
  have cf:Continuous (fun s=>∫z in (0:ℝ)..s,c.curvature z) := continuous_iff_continuousAt.mpr
    (fun s=>(intervalIntegral.integral_hasDerivAt_right (c.curvature_continuous.intervalIntegrable 0 s)
      (c.curvature_continuous.stronglyMeasurableAtFilter _ _) c.curvature_continuous.continuousAt).continuousAt)
  have cw:Continuous (bendWeight c a m) :=
    ((Real.continuous_cos.comp (cf.sub continuous_const)).sub continuous_const).sqrt
  have b:=opposedBending_le hx.1 xy hy.2 hd pos c.curvature_continuous cw (fun s=>Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left b c.period_pos.le).trans_lt
  simpa only [A,mul_div_assoc,mul_assoc] using err

end ClosedSimilarity.LowBending.ClosedFrenetCurve
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.signed_bending_leakage
