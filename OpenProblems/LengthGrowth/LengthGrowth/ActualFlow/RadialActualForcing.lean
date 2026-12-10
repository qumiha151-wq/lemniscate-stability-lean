import LengthGrowth.ActualFlow.RadialForceAbsorption

noncomputable section
open scoped ContDiff
namespace LengthGrowth.RadialWiener.Coefficients

def complexify (f : ℝ → ℝ) (x : ℝ) : ℂ := f x
def realJet (m : ℝ) (h : ℝ → ℝ) (j : ℕ) (x : ℝ) := (1/m)^j * iteratedDeriv j h x

theorem iterated_complexify (h : ℝ → ℝ) (sm : ContDiff ℝ ∞ h) (j : ℕ) :
    iteratedDeriv j (complexify h)=complexify (iteratedDeriv j h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    have d := (contDiff_infty.mp sm (j+1)).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j) x
    exact d.hasDerivAt.ofReal_comp.deriv

theorem jet_complexify (m : ℝ) (h : ℝ → ℝ) (sm : ContDiff ℝ ∞ h) (j : ℕ) (x : ℝ) :
    angularJet m (complexify h) j x=(realJet m h j x : ℂ) := by
  rw [angularJet,iterated_complexify h sm]
  simp [realJet,complexify,Complex.real_smul]

theorem row_complexify (e : JetTerm) (m : ℝ) (h : ℝ → ℝ) (sm : ContDiff ℝ ∞ h) (x : ℝ) :
    jetRow e m (complexify h) x =
      (e.value (realJet m h 0 x) (realJet m h 1 x) (realJet m h 2 x) (realJet m h 3 x) (realJet m h 4 x) : ℂ) := by
  unfold jetRow
  rw [←Fin.prod_univ_fun_getElem,e.orders_product (fun j => angularJet m (complexify h) j x)]
  simp only [jet_complexify m h sm,JetTerm.value,Complex.real_smul]
  push_cast
  ring

theorem polynomial_complexify (terms : List JetTerm) (m : ℝ) (h : ℝ → ℝ) (sm : ContDiff ℝ ∞ h) (x : ℝ) :
    polynomialField terms m (complexify h) x =
      (((terms.map (fun e=>e.value (realJet m h 0 x) (realJet m h 1 x) (realJet m h 2 x)
        (realJet m h 3 x) (realJet m h 4 x))).sum : ℝ) : ℂ) := by
  induction terms with
  | nil => simp [polynomialField]
  | cons e l ih =>
    change jetRow e m (complexify h) x+polynomialField l m (complexify h) x=_
    rw [ih,row_complexify e m h sm]
    simp

def actualForcing (m : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  let h₀ := realJet m h 0 x
  let p := realJet m h 1 x
  let q := realJet m h 2 x
  let c := realJet m h 3 x
  let d := realJet m h 4 x
  radialRhs h₀ p q c d-(-d-(5/2)*q-2*h₀)

theorem actual_forcing_periodic (m : ℝ) {h : ℝ → ℝ} (per : Function.Periodic h period) :
    Function.Periodic (actualForcing m h) period := by
  have iter (j : ℕ) : Function.Periodic (iteratedDeriv j h) period := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using per
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ,←deriv_comp_add_const]
      exact congrArg (fun g : ℝ → ℝ => deriv g x) (funext ih)
  have p (j) (x) : realJet m h j (x+period)=realJet m h j x := by simp only [realJet,iter j x]
  intro x
  simp only [actualForcing,p]

theorem actual_forcing_smooth (m : ℝ) {h : ℝ → ℝ} (sm : ContDiff ℝ ∞ h)
    (pos : ∀x,0<1+h x) : ContDiff ℝ ∞ (actualForcing m h) := by
  have iter (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j h) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using sm
    | succ j ih => rw [iteratedDeriv_succ];exact (contDiff_infty_iff_deriv.mp ih).2
  have sj (j : ℕ) : ContDiff ℝ ∞ (realJet m h j) := contDiff_const.mul (iter j)
  let J := realJet m h
  have p (x) : 0<1+J 0 x := by simpa [J,realJet] using pos x
  have W (x) : 0 < speedSq (1+J 0 x) (J 1 x) := by
    unfold speedSq;nlinarith [sq_pos_of_pos (p x),sq_nonneg (J 1 x)]
  have num : ContDiff ℝ ∞ (fun x => forceNum (1+J 0 x) (J 1 x) (J 2 x) (J 3 x) (J 4 x)) := by
    unfold forceNum curvatureNum curvatureNum₁ curvatureNum₂ speedSq speedSq₁ speedSq₂
    fun_prop (disch := assumption)
  have den : ContDiff ℝ ∞ (fun x => 2*(1+J 0 x)*(speedSq (1+J 0 x) (J 1 x))^4) := by
    unfold speedSq
    fun_prop (disch := assumption)
  have quotient := num.div den (fun x => mul_ne_zero (mul_ne_zero (by norm_num) (p x).ne') (pow_ne_zero _ (W x).ne'))
  change ContDiff ℝ ∞ (fun x => forceNum (1+J 0 x) (J 1 x) (J 2 x) (J 3 x) (J 4 x)/
    (2*(1+J 0 x)*speedSq (1+J 0 x) (J 1 x)^4)-(1+J 0 x)/2-(-J 4 x-(5/2)*J 2 x-2*J 0 x))
  exact (quotient.sub ((contDiff_const.add (sj 0)).div_const 2)).sub
    ((((sj 4).neg.sub (contDiff_const.mul (sj 2))).sub (contDiff_const.mul (sj 0))))

theorem actual_force_polynomial (m : ℝ) (h : ℝ → ℝ) (sm : ContDiff ℝ ∞ h)
    (pos : ∀x,0<1+h x) (x : ℝ) :
    2*(1+polynomialField denominatorTerms m (complexify h) x) * complexify (actualForcing m h) x =
      polynomialField jetTerms m (complexify h) x := by
  rw [polynomial_complexify _ m h sm,polynomial_complexify _ m h sm]
  change 2*(1+_) * ((actualForcing m h x : ℝ):ℂ) = _
  unfold actualForcing
  have hp : 0<1+realJet m h 0 x := by simpa [realJet] using pos x
  exact_mod_cast rational_force_identity (realJet m h 0 x) (realJet m h 1 x) (realJet m h 2 x)
    (realJet m h 3 x) (realJet m h 4 x) hp

theorem positive_radius_of_moment {m : ℝ} (hm : 0<m) (h : ℝ → ℝ) (sm : ContDiff ℝ ∞ h)
    (per : Function.Periodic h period) (small : moment m 1 (complexify h) ≤ basinRadius) (x : ℝ) :
    0 < 1+h x := by
  let g := complexify h
  have smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp sm
  have periodic : Function.Periodic g period := fun y => congrArg Complex.ofReal (per y)
  have s0 := slice_has_all_moments hm smooth periodic 0
  have s1 := slice_has_all_moments hm smooth periodic 1
  have s : Summable (fun n => weight (coverFreq m n)*‖coeff g n‖) := by simpa [hasMoment] using s1
  have inversion := height_at_physical_angle g smooth.continuous periodic
    (by simpa [hasMoment] using s0) m (m*x)
  rw [mul_div_cancel_left₀ x hm.ne'] at inversion
  have bd := (slope_reconstruction (coverFreq m) (coeff g) s).2.2 (m*x)
  have hh : h x = radialHeight (coverFreq m) (coeff g) (m*x) := inversion
  have cap : radialMass (coverFreq m) (coeff g) ≤ 1/4194304 := by
    simpa [g,moment,radialMass,basinRadius] using small
  rw [←hh] at bd
  linarith [neg_le_abs (h x),abs_nonneg (radialSlope (coverFreq m) (coeff g) (m*x))]

/-- The bound is for Fourier integrals of the actual rational nonlinear
force of a positive radial profile, with no forcing estimate in its inputs. -/
theorem actual_force_small {m : ℝ} (hm : 0<m) (h : ℝ → ℝ) (sm : ContDiff ℝ ∞ h)
    (per : Function.Periodic h period)
    (small : moment m 1 (complexify h) ≤ basinRadius) :
    moment m 1 (complexify (actualForcing m h)) ≤ moment m 5 (complexify h)/512 := by
  have sc {g : ℝ → ℝ} (s : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (complexify g) := Complex.ofRealCLM.contDiff.comp s
  have pc {g : ℝ → ℝ} (p : Function.Periodic g period) : Function.Periodic (complexify g) period := by
    intro x;exact congrArg Complex.ofReal (p x)
  have pos := positive_radius_of_moment hm h sm per small
  exact force_absorption_of_identity hm _ _ (sc sm) (pc per) (sc (actual_forcing_smooth m sm pos))
    (pc (actual_forcing_periodic m per)) small (actual_force_polynomial m h sm pos)

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.actual_force_small
