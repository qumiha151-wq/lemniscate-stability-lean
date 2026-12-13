import LengthGrowth.ActualFlow.OdeSpatial

/-! Interchanging a positive-time derivative with arbitrary spatial
derivatives. A primitive from zero is used only in differences, so no
time differentiation at zero is required. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

variable {f g : ℝ → ℝ → ℝ}

theorem AllSpace.inv (h : AllSpace f) (hp : ∀ t z, 0 < f t z) :
    AllSpace (fun t z => (f t z)⁻¹) := by
  have hc : Continuous (Function.uncurry (fun t z => (f t z)⁻¹)) :=
    h.cont.inv₀ (fun p => (hp p.1 p.2).ne')
  intro n
  induction n with
  | zero => exact hc
  | succ n ih =>
    refine OdeSpace.of_step hc ?_ ((h.deriv.neg n).mul (ih.mul ih))
    intro t z
    have hd := ((h.smooth t).differentiable (by simp) z).hasDerivAt
    apply (hd.inv (hp t z).ne').congr_deriv
    rw [div_eq_mul_inv,← inv_pow,sq]

theorem smooth_swap_one (hf : AllSpace f) (hg : AllSpace g)
    (hd : ∀ t, 0 < t → ∀ z, HasDerivAt (fun r => f r z) (g t z) t)
    {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun r => deriv (f r) z) (deriv (g t) z) t := by
  let I := fun r y => ∫ s in (0:ℝ)..r, g s y
  let J := fun r y => ∫ s in (0:ℝ)..r, deriv (g s) y
  have dI (r y : ℝ) : HasDerivAt (I r) (J r y) y :=
    ode_initial_integral hg.cont hg.deriv.cont
      (fun s x => ((hg.smooth s).differentiable (by simp) x).hasDerivAt) r y
  have he (r : ℝ) (hr : 0 < r) : f r = fun y => I r y + (f t y - I t y) := by
    funext y
    have hc : Continuous (fun s => g s y) :=
      hg.cont.comp (continuous_id'.prodMk continuous_const)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := t) (b := r) (f := fun s => f s y) (f' := fun s => g s y)
      (fun s hs => hd s ((lt_min ht hr).trans_le hs.1) y) (hc.intervalIntegrable _ _)
    have hj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable t r)
    unfold I
    linarith
  have hc : Continuous (fun s => deriv (g s) z) :=
    hg.deriv.cont.comp (continuous_id'.prodMk continuous_const)
  have dj : HasDerivAt (fun r => J r z) (deriv (g t) z) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine (dj.add_const (deriv (f t) z - J t z)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  rw [he r hr]
  have df := ((hf.smooth t).differentiable (by simp) z).hasDerivAt
  exact ((dI r z).add (df.sub (dI t z))).deriv

theorem smooth_swap (hf : AllSpace f) (hg : AllSpace g)
    (hd : ∀ t, 0 < t → ∀ z, HasDerivAt (fun r => f r z) (g t z) t)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun r => iteratedDeriv n (f r) z) (iteratedDeriv n (g t) z) t := by
  induction n generalizing f g with
  | zero => simpa only [iteratedDeriv_zero] using hd t ht z
  | succ n ih =>
    simp_rw [iteratedDeriv_succ']
    exact ih hf.deriv hg.deriv (fun r hr => smooth_swap_one hf hg hd hr)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.inv
#print axioms LengthGrowth.RotatingFront.Rows.Join.smooth_swap_one
#print axioms LengthGrowth.RotatingFront.Rows.Join.smooth_swap

