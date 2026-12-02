import LengthGrowth.ActualFlow.StripForceWindow

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem stress_chord_remainder {a b err : ℝ} {S : ℂ} (ab : a≤b)
    (osc : ∀s∈Icc a b, ‖c.stress s-S‖≤err) :
    ‖(c.curve b-c.curve a)*conj S - ((∫s in a..b,c.curvature s^2/2 : ℝ):ℂ)‖
      ≤ (b-a)*err + |c.curvature b-c.curvature a| := by
  let g := fun s=>c.tangent s*conj (S-c.stress s)
  have gc : Continuous g := c.tangent_continuous.mul (continuous_conj.comp (continuous_const.sub c.stress_continuous))
  have eqg (s:ℝ) : g s = (c.tangent s*conj S + (c.curvature₁ s:ℂ)*I) - ((c.curvature s^2/2:ℝ):ℂ) := by
    have eq := c.tangent_mul_star_stress s
    change c.tangent s * conj (c.stress s) = _ at eq
    dsimp only [g]
    rw [map_sub,mul_sub,eq]
    push_cast
    ring
  have mass := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=g) ab
  have le := intervalIntegral.integral_mono_on (μ:=volume) ab (gc.norm.intervalIntegrable a b)
    (intervalIntegrable_const (b:=b) (a:=a) (c:=err)) (fun s hs=>by
      simpa only [g,norm_mul,c.tangent_unit,one_mul,Complex.norm_conj,norm_sub_rev] using osc s hs)
  have integ : (∫s in a..b,g s) = (c.curve b-c.curve a)*conj S +
        ((c.curvature b-c.curvature a:ℝ):ℂ)*I - ((∫s in a..b,c.curvature s^2/2:ℝ):ℂ) := by
    have dc (s:ℝ) := (c.curve_deriv s).mul_const (conj S)
    have dk (s:ℝ) := ((c.curvature_deriv s).ofReal_comp).mul_const I
    have cc := (c.tangent_continuous.mul_const (conj S)).add
      ((Complex.continuous_ofReal.comp c.curvature₁_continuous).mul_const I)
    have de := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
      (fun s _=>(dc s).add (dk s)) (cc.intervalIntegrable _ _)
    change (∫ s in a..b,c.tangent s*conj S+(c.curvature₁ s:ℂ)*I) =
      (c.curve b*conj S+(c.curvature b:ℂ)*I) - (c.curve a*conj S+(c.curvature a:ℂ)*I) at de
    simp_rw [eqg]
    rw [intervalIntegral.integral_sub (f:=fun s=>c.tangent s*conj S+(c.curvature₁ s:ℂ)*I)
      (g:=fun s=>((c.curvature s^2/2:ℝ):ℂ)) (cc.intervalIntegrable _ _)
      ((Complex.continuous_ofReal.comp ((c.curvature_continuous.pow 2).div_const 2)).intervalIntegrable _ _),
      de,intervalIntegral.integral_ofReal]
    push_cast
    ring
  rw [integ] at mass
  rw [intervalIntegral.integral_const,smul_eq_mul] at le
  let A := (c.curve b-c.curve a)*conj S - ((∫s in a..b,c.curvature s^2/2:ℝ):ℂ)
  let V := ((c.curvature b-c.curvature a:ℝ):ℂ)*I
  have e : ‖A+V‖≤(b-a)*err := by
    apply le_trans _ (mass.trans le)
    apply le_of_eq
    congr 1
    dsimp [A,V]
    ring
  have tri := norm_sub_le (A+V) V
  rw [add_sub_cancel_right] at tri
  exact tri.trans (add_le_add e (by simp only [V,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,le_refl]))

/-- A long, almost straight chord on either side of a supporting point is
incompatible with both the supporting line and the two transverse walls. -/
theorem halfstrip_chord_impossible {U V d : ℂ} {q p : ℝ}
    (unit : ‖d‖=1) (forward : U.re≤0) (backward : 0≤V.re)
    (height : |U.im|≤2) (qp : 2048≤q) (pp : 2048≤p)
    (eu : ‖U-(q:ℂ)*d‖≤256) (ev : ‖V-(p:ℂ)*d‖≤256) : False := by
  have xr := (Complex.abs_re_le_norm (U-(q:ℂ)*d)).trans eu
  have yr := (Complex.abs_im_le_norm (U-(q:ℂ)*d)).trans eu
  have xs := (Complex.abs_re_le_norm (V-(p:ℂ)*d)).trans ev
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] at xr yr xs
  obtain ⟨xlo,xhi⟩:=abs_le.mp xr
  obtain ⟨ylo,yhi⟩:=abs_le.mp yr
  obtain ⟨wlo,whi⟩:=abs_le.mp xs
  obtain ⟨hlo,hhi⟩:=abs_le.mp height
  have reLo : -(1/4:ℝ)≤d.re := by
    by_contra! no
    have b:=mul_lt_mul_of_pos_left no (show 0<p by linarith)
    linarith
  have reHi : d.re≤(1/4:ℝ) := by
    by_contra! no
    have b:=mul_lt_mul_of_pos_left no (show 0<q by linarith)
    linarith
  have imLo : -(1/4:ℝ)≤d.im := by
    by_contra! no
    have b:=mul_lt_mul_of_pos_left no (show 0<q by linarith)
    linarith
  have imHi : d.im≤(1/4:ℝ) := by
    by_contra! no
    have b:=mul_lt_mul_of_pos_left no (show 0<q by linarith)
    linarith
  have norm := Complex.normSq_eq_norm_sq d
  rw [Complex.normSq_apply,unit] at norm
  nlinarith only [norm,mul_nonneg (sub_nonneg.mpr reHi) (sub_nonneg.mpr reLo),
    mul_nonneg (sub_nonneg.mpr imHi) (sub_nonneg.mpr imLo)]

end LengthGrowth.ClosedFrenetCurve
