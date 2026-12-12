import LengthGrowth.ActualFlow.JoinInverse
import LengthGrowth.ActualFlow.GateModes

/-! Effect of the calibrated initial-data correctors on the observed equation.
The temporal components are the weighted *physical* derivatives. The
derivative of the time weight is therefore absent from the residual. -/

noncomputable section
open MeasureTheory Filter Set
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector Matching Quarter

set_option maxHeartbeats 750000

def model (a : Profile) (R : ℝ) (Y : Fields) (t x : ℝ) : ℂ :=
  Y.2 t x - (applyJet (-a.w) (fun i => Y.1 i t x) +
    (core (lengthAt R a.w t) x : ℂ) * defectAt a Y.1 t x)

def pointDefect (a : Profile) (U : Fin 5 → ℝ → ℂ) (x : ℝ) : ℂ :=
  (c₂ (profileState a x) : ℂ) * U 2 x +
  (c₁ (profileState a x) : ℂ) * U 1 x +
  (c₀ (profileState a x) : ℂ) * U 0 x +
  ∫ r, (integralKernel a.k (x,r) : ℂ) * U 0 r ∂half

def form (a : Profile) (R t : ℝ) (U : Fin 5 → ℝ → ℂ) (V : ℝ → ℂ) (x : ℝ) : ℂ :=
  V x - (applyJet (-a.w) (fun i => U i x) +
    (core (lengthAt R a.w t) x : ℂ) * pointDefect a U x)

/-- The nonlocal perturbation only reads the initial spatial segment. -/
theorem pointDefect_congr (a : Profile) {U W : Fin 5 → ℝ → ℂ} {x : ℝ}
    (hx : ∀ i, U i x = W i x) (hr : ∀ᵐ r ∂half, r < x → U 0 r = W 0 r) :
    pointDefect a U x = pointDefect a W x := by
  rw [pointDefect,pointDefect,hx 2,hx 1,hx 0]
  congr 1
  apply integral_congr_ae
  filter_upwards [hr] with r he
  by_cases h : r < x
  · rw [he h]
  have ho : (x,r) ∉ wedge := fun hw => h hw.2
  rw [integralKernel,triangle,indicator_of_notMem ho,Complex.ofReal_zero,zero_mul,zero_mul]

theorem form_model (a : Profile) (R : ℝ) (Y : Fields) (t : ℝ)
    {U : Fin 5 → ℝ → ℂ} {V : ℝ → ℂ}
    (hu : ∀ i, ⇑(Y.1 i t) =ᵐ[half] U i) (hv : ⇑(Y.2 t) =ᵐ[half] V) :
    ∀ᵐ x ∂half, model a R Y t x = form a R t U V x := by
  filter_upwards [ae_all_iff.mpr hu,hv] with x hx he
  have hd : defectAt a Y.1 t x = pointDefect a U x :=
    pointDefect_congr a (U := fun i r => Y.1 i t r) hx
      ((hu 0).mono fun _ h _ => h)
  rw [model,form,hd,he,funext hx]

def shiftSpace (a : Profile) (R η C : ℝ) (w v : ℝ → ℝ) (Y : Fields) (z : ℝ × ℝ)
    (t : ℝ) (i : Fin 5) (x : ℝ) : ℂ :=
  Y.1 i t x + ((Real.exp (η*t) * (z.1 * fastSpace w R a.w i.val t x +
    (z.2-C*z.1) * spaceTerm v R a.w i.val t x) : ℝ) : ℂ)

def shiftTime (a : Profile) (R η C : ℝ) (w v : ℝ → ℝ) (Y : Fields) (z : ℝ × ℝ)
    (t x : ℝ) : ℂ :=
  Y.2 t x + ((Real.exp (η*t) * (z.1 * fastTime w R a.w t x +
    (z.2-C*z.1) * timeTerm v R a.w t x) : ℝ) : ℂ)

def shiftForce (a : Profile) (R η C : ℝ) (w v : ℝ → ℝ) (z : ℝ × ℝ) (t x : ℝ) : ℂ :=
  ((Real.exp (η*t) * (z.1 * fastDrift w (fun _ => -a.w) R a.w t x +
    (z.2-C*z.1) * driftTerm v (fun _ => -a.w) R a.w t x) : ℝ) : ℂ)

private def freeDefect (ω : ℝ) (W : Fin 5 → ℝ) (q : ℝ) : ℝ :=
  q + W 4 + 5/2 * W 2 + 2 * W 0 - (-ω) * W 1

private theorem free_fast (w : ℝ → ℝ) (R ω t x : ℝ) :
    fastDrift w (fun _ => -ω) R ω t x =
      freeDefect ω (fun i => fastSpace w R ω i.val t x) (fastTime w R ω t x) := by
  simp [fastDrift,freeDefect,fastSpace]

private theorem free_slow (v : ℝ → ℝ) (R ω t x : ℝ) :
    driftTerm v (fun _ => -ω) R ω t x =
      freeDefect ω (fun i => spaceTerm v R ω i.val t x) (timeTerm v R ω t x) := by
  simp [driftTerm,movingError,freeDefect,spaceTerm,timeTerm]

private theorem shift_algebra (ω b c e q r : ℝ) (W X : Fin 5 → ℝ)
    (D J : ℂ) (U : Fin 5 → ℂ) :
    D + ((e * (b*q + c*r) : ℝ) : ℂ) -
      (applyJet (-ω) (fun i => U i + ((e * (b*W i + c*X i) : ℝ) : ℂ)) + J) =
      D - (applyJet (-ω) U + J) +
      ((e * (b * freeDefect ω W q + c * freeDefect ω X r) : ℝ) : ℂ) := by
  unfold applyJet freeDefect
  push_cast
  ring

variable {a : Profile} {R M N : ℝ} {w v : ℝ → ℝ}

theorem shiftSpace_core (hw : UnitMass R M w) (hv : Normalized R N v)
    (hR : 1 ≤ R) (hω : 0 ≤ a.w) (η C : ℝ) (Y : Fields) (z : ℝ × ℝ)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ≤ lengthAt R a.w t / 4) (i : Fin 5) :
    shiftSpace a R η C w v Y z t i x = Y.1 i t x := by
  rw [lengthAt,max_eq_left ht] at hx
  have he : R/2 < R+a.w*t-x := by linarith [mul_nonneg hω ht]
  rw [shiftSpace,fastSpace,spaceTerm,fast_jet,transported_jet,
    (hw.outside _ (.inr he)).iteratedDeriv_eq i.val,
    (hv.outside _ (.inr he)).iteratedDeriv_eq i.val]
  simp

theorem model_shift (hw : UnitMass R M w) (hv : Normalized R N v)
    (hR : 1 ≤ R) (hω : 0 ≤ a.w) (η C : ℝ) (Y : Fields) (z : ℝ × ℝ)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    form a R t (shiftSpace a R η C w v Y z t) (shiftTime a R η C w v Y z t) x =
      model a R Y t x + shiftForce a R η C w v z t x := by
  have hL := hR.trans (length_min hω R t)
  have hd : (core (lengthAt R a.w t) x : ℂ) *
      pointDefect a (shiftSpace a R η C w v Y z t) x =
      (core (lengthAt R a.w t) x : ℂ) * defectAt a Y.1 t x := by
    rcases le_total (lengthAt R a.w t/5) x with h|h
    · rw [core_zero hL h,Complex.ofReal_zero,zero_mul,zero_mul]
    have hq : x ≤ lengthAt R a.w t/4 := by linarith
    have eq := shiftSpace_core hw hv hR hω η C Y z t ht
    exact congrArg ((core (lengthAt R a.w t) x : ℂ) * ·)
      (pointDefect_congr a (W := fun i r => Y.1 i t r) (eq x hq)
        (Eventually.of_forall fun r hr => eq r (hr.le.trans hq) 0))
  rw [form,hd,model,shiftForce,free_fast,free_slow]
  exact shift_algebra a.w z.1 (z.2-C*z.1) (Real.exp (η*t)) (fastTime w R a.w t x)
    (timeTerm v R a.w t x) (fun i => fastSpace w R a.w i.val t x)
    (fun i => spaceTerm v R a.w i.val t x) (Y.2 t x) _ (fun i => Y.1 i t x)

theorem model_shift_ae (hw : UnitMass R M w) (hv : Normalized R N v)
    (hR : 1 ≤ R) (hω : 0 ≤ a.w) (η C : ℝ) (Y : Fields) (z : ℝ × ℝ)
    {Z : Fields}
    (hU : ∀ i, Reads (Z.1 i) (fun t x => shiftSpace a R η C w v Y z t i x))
    (hV : Reads Z.2 (shiftTime a R η C w v Y z)) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, model a R Z t x =
      model a R Y t x + shiftForce a R η C w v z t x := by
  filter_upwards [ae_all_iff.mpr hU,hV,half_pos] with t hu ht hp
  exact (form_model a R Z t (U := shiftSpace a R η C w v Y z t) hu ht).mono fun x hx =>
    hx.trans (model_shift hw hv hR hω η C Y z t hp.le x)

/-- Apply the correction to an actual field tuple. The new right-hand side
is the old one plus the two weighted residual columns. -/
theorem shift_reference (hw : UnitMass R M w) (hv : Normalized R N v)
    (hR : 1 ≤ R) (hω : 0 ≤ a.w) (η C : ℝ) (Y : Fields) (z : ℝ × ℝ)
    {Z : Fields} {f g : Forcing}
    (hU : ∀ i, Reads (Z.1 i) (fun t x => shiftSpace a R η C w v Y z t i x))
    (hV : Reads Z.2 (shiftTime a R η C w v Y z))
    (hf : Reference a R f Y) (hg : Reads g (shiftForce a R η C w v z)) :
    Reference a R (f + g) Z := by
  filter_upwards [model_shift_ae hw hv hR hω η C Y z hU hV,hf,hg,Lp.coeFn_add f g]
    with t he hs ht ha
  rw [ha,Pi.add_apply]
  filter_upwards [he,hs,ht,Lp.coeFn_add (f t) (g t)] with x hx hy hz hk
  intro hl
  change (model a R Z t x).re = _
  rw [hx,hk,Pi.add_apply,hz,Complex.add_re,Complex.add_re]
  exact congrArg (· + (shiftForce a R η C w v z t x).re) (hy hl)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.model_shift
#print axioms LengthGrowth.RotatingFront.Rows.Join.model_shift_ae
#print axioms LengthGrowth.RotatingFront.Rows.Join.shift_reference
