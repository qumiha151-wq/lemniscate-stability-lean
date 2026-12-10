import Migration.FourierEarlySquare

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.FourierWitness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem early_envelope_caps :
    (RiccatiRows.rows.take 92).all
      (fun q=>decide (RiccatiRows.EarlyFallback.num q≤11*RiccatiRows.EarlyFallback.den))=true :=
  by decide +kernel

theorem early_envelope_le_eleven (q : RiccatiRows.Row) (hq : q∈RiccatiRows.rows.take 92) :
    RiccatiRows.EarlyFallback.envelope q≤11 := by
  have finite:=of_decide_eq_true (List.all_eq_true.mp early_envelope_caps q hq)
  unfold RiccatiRows.EarlyFallback.envelope
  apply (div_le_iff₀ (show (0:ℝ)<RiccatiRows.EarlyFallback.den by norm_num [RiccatiRows.EarlyFallback.den,RiccatiRows.scale])).mpr
  exact_mod_cast finite

/-- The periodic flux only uses the value and first derivative of the variation. -/
theorem early_integral (E L : ℝ) (pos : 0≤L) (k w j z d e : ℝ→ℝ)
    (dk : ∀x,HasDerivAt k (w x) x) (dw : ∀x,HasDerivAt w (j x) x) (cj : Continuous j)
    (dz : ∀x,HasDerivAt z (d x) x) (dd : ∀x,HasDerivAt d (e x) x) (ce : Continuous e)
    (pk : k L=k 0) (pw : w L=w 0) (pz : z L=z 0) (pd : d L=d 0)
    (cap : ∀x∈Set.Icc 0 L,earlyPotential (k x) (w x)≤E) :
    (∫x in (0:ℝ)..L,squareForm 0 (k x) (w x) (j x) (z x) (d x) (e x))≤E*∫x in (0:ℝ)..L,(z x)^2 := by
  let Q:=fun (a x : ℝ)=>squareForm a (k x) (w x) (j x) (z x) (d x) (e x)
  let F:=fun x=>(7/2:ℝ)*(k x^2*z x*d x-k x*w x*z x^2)
  have flux (x) : HasDerivAt F (Q 0 x-Q (7/4) x) x := by
    apply ((((((dk x).pow 2).mul (dz x)).mul (dd x)).sub (((dk x).mul (dw x)).mul ((dz x).pow 2))).const_mul (7/2)).congr_deriv
    dsimp [Q,squareForm,potential];ring
  have ck : Continuous k := continuous_iff_continuousAt.mpr fun x=>(dk x).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x=>(dw x).continuousAt
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun x=>(dz x).continuousAt
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun x=>(dd x).continuousAt
  have cq (a) : Continuous (Q a) := by unfold Q squareForm potential;fun_prop
  have id:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=L) (fun x _=>flux x)
    (((cq 0).sub (cq (7/4))).intervalIntegrable ..)
  have equal : (∫x in (0:ℝ)..L,Q 0 x)=∫x in (0:ℝ)..L,Q (7/4) x := by
    apply sub_eq_zero.mp
    rw [←intervalIntegral.integral_sub ((cq 0).intervalIntegrable ..) ((cq (7/4)).intervalIntegrable ..)]
    simpa only [F,pk,pw,pz,pd,sub_self] using id
  change (∫x in (0:ℝ)..L,Q 0 x)≤_
  rw [equal,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on pos ((cq (7/4)).intervalIntegrable ..) ((continuous_const.mul (cz.pow 2)).intervalIntegrable ..)
  intro x hx
  have u:=squareForm_le (7/4) (k x) (w x) (j x) (z x) (d x) (e x) (by norm_num)
  rw [potential_seven_fourths] at u
  exact u.trans (mul_le_mul_of_nonneg_right (cap x hx) (sq_nonneg (z x)))

end MigrationGeometry.NormalJacobi.FourierWitness
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.early_integral
