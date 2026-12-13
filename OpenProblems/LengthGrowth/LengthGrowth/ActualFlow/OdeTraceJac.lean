import LengthGrowth.ActualFlow.OdeTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The initial-coordinate derivative of a scalar characteristic.
An averaged spatial derivative replaces the difference quotient of
the field even when two trajectories have the same value. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 650000

variable {V Z D : ℝ → ℝ → ℝ}

def traceJac (D Z : ℝ → ℝ → ℝ) (t x : ℝ) :=
  Real.exp (∫ r in (0:ℝ)..t, D r (Z r x))

private def traceMean (D Z : ℝ → ℝ → ℝ) (x y t : ℝ) :=
  ∫ s in (0:ℝ)..1, D t (Z t x + s * (Z t y - Z t x))

private theorem traceMean_cont (hz : Continuous (Function.uncurry Z))
    (hc : Continuous (Function.uncurry D)) (x : ℝ) :
    Continuous (Function.uncurry (traceMean D Z x)) := by
  let A := fun q : ℝ × ℝ => fun s : ℝ =>
    D q.2 (Z q.2 x + s * (Z q.2 q.1 - Z q.2 x))
  have ha : Continuous (Function.uncurry A) := by
    change Continuous (fun p : (ℝ × ℝ) × ℝ => Function.uncurry D
      (p.1.2, Function.uncurry Z (p.1.2,x) + p.2 *
        (Function.uncurry Z (p.1.2,p.1.1) - Function.uncurry Z (p.1.2,x))))
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ha 0 1

private theorem traceMean_eq (hc : Continuous (Function.uncurry D))
    (hd : ∀ t z, HasDerivAt (V t) (D t z) z) (Z : ℝ → ℝ → ℝ) (x y t : ℝ) :
    traceMean D Z x y t * (Z t y - Z t x) = V t (Z t y) - V t (Z t x) := by
  let A := fun s : ℝ => Z t x + s * (Z t y - Z t x)
  have ha : Continuous A := by unfold A; fun_prop
  have hh (s : ℝ) : HasDerivAt (V t ∘ A) (D t (A s) * (Z t y - Z t x)) s := by
    apply (hd t (A s)).comp s
    simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (Z t y - Z t x)).const_add (Z t x))
  have hi : Continuous (fun s => D t (A s) * (Z t y - Z t x)) :=
    ((hc.uncurry_left t).comp ha).mul continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun s _ => hh s) (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const,Function.comp_apply,Function.comp_apply,
    show A 1 = Z t y by unfold A; ring,show A 0 = Z t x by unfold A; ring] at he
  exact he

private theorem OdeTrace.difference (h : OdeTrace V Z) (hc : Continuous (Function.uncurry D))
    (hd : ∀ t z, HasDerivAt (V t) (D t z) z) (x y t : ℝ) :
    Z t y - Z t x = (y-x) * Real.exp (∫ r in (0:ℝ)..t, traceMean D Z x y r) := by
  let A := traceMean D Z x y
  let I := fun s => ∫ r in (0:ℝ)..s, A r
  let P := fun s => (Z s y - Z s x) * Real.exp (-I s)
  have hA : Continuous A := (traceMean_cont h.cont hc x).uncurry_left y
  have hp (r : ℝ) : HasDerivAt P 0 r := by
    have hi : HasDerivAt I (A r) r := (hA.integral_hasStrictDerivAt 0 r).hasDerivAt
    apply (((h.rate r y).sub (h.rate r x)).mul hi.neg.exp).congr_deriv
    rw [← traceMean_eq hc hd Z]
    simp only [A,Pi.sub_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
    (fun r _ => hp r) intervalIntegrable_const
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at he
  have hy : P 0 = y-x := by simp [P,h.start,I]
  rw [he.trans hy |>.symm]
  change _ = ((Z t y - Z t x) * Real.exp (-I t)) * Real.exp (I t)
  rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem OdeTrace.jacobian (h : OdeTrace V Z) (hc : Continuous (Function.uncurry D))
    (hd : ∀ t z, HasDerivAt (V t) (D t z) z) (t x : ℝ) :
    HasDerivAt (Z t) (traceJac D Z t x) x := by
  let F := fun y => Real.exp (∫ r in (0:ℝ)..t, traceMean D Z x y r)
  have hF : Continuous F :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (traceMean_cont h.cont hc x) 0 t).rexp
  have he : F x = traceJac D Z t x := by simp [F,traceMean,traceJac]
  rw [← he,hasDerivAt_iff_tendsto_slope]
  refine ((hF.tendsto x).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field,h.difference hc hd,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hy)]

theorem OdeTrace.jacobian_cont (h : OdeTrace V Z) (hc : Continuous (Function.uncurry D)) :
    Continuous (Function.uncurry (traceJac D Z)) := by
  let F := fun x r => D r (Z r x)
  have hf : Continuous (Function.uncurry F) :=
    hc.comp (continuous_snd.prodMk (h.cont.comp (continuous_snd.prodMk continuous_fst)))
  have hi : Continuous (fun p : ℝ × ℝ => ∫ r in (0:ℝ)..p.2, F p.1 r) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hf
  exact (hi.comp (continuous_snd.prodMk continuous_fst)).rexp

theorem OdeTrace.jacobian_pos (h : OdeTrace V Z) (hc : Continuous (Function.uncurry D))
    (hd : ∀ t z, HasDerivAt (V t) (D t z) z) (t x : ℝ) :
    0 < deriv (Z t) x := by
  rw [(h.jacobian hc hd t x).deriv]
  exact Real.exp_pos _

/-- Differentiating a parameter integral with a continuous partial
derivative, by integrating the same averaged slopes. -/
theorem ode_initial_integral (hv : Continuous (Function.uncurry V))
    (hc : Continuous (Function.uncurry D))
    (hd : ∀ t z, HasDerivAt (V t) (D t z) z) (t x : ℝ) :
    HasDerivAt (fun y => ∫ r in (0:ℝ)..t, V r y) (∫ r in (0:ℝ)..t, D r x) x := by
  let idZ := fun _ y : ℝ => y
  let F := fun y => ∫ r in (0:ℝ)..t, traceMean D idZ x y r
  have hz : Continuous (Function.uncurry idZ) := continuous_snd
  have hF : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (traceMean_cont hz hc x) 0 t
  have he : F x = ∫ r in (0:ℝ)..t, D r x := by simp [F,traceMean,idZ]
  rw [← he,hasDerivAt_iff_tendsto_slope]
  refine ((hF.tendsto x).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hi (w : ℝ) : IntervalIntegrable (fun r => V r w) volume 0 t :=
    (hv.comp (continuous_id'.prodMk (continuous_const (y := w)))).intervalIntegrable 0 t
  rw [slope_def_field,← intervalIntegral.integral_sub (hi y) (hi x)]
  have hm (r : ℝ) : V r y - V r x = traceMean D idZ x y r * (y-x) :=
    (traceMean_eq hc hd idZ x y r).symm
  simp_rw [hm]
  rw [intervalIntegral.integral_mul_const,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ode_initial_integral

#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.jacobian
#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.jacobian_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.jacobian_pos

