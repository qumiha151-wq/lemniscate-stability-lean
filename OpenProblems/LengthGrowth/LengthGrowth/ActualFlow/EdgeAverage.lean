import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Measure

/-! Forward averages on the time line. We integrate the continuous translation
orbit in L². Testing on finite intervals identifies this integral with the
pointwise moving integral, without choosing joint representatives. -/

noncomputable section
open MeasureTheory Filter Set Topology

namespace LengthGrowth.RotatingFront.Rows.Edge

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Forward time average, using oriented intervals. -/
def avg (h : ℝ) (u : ℝ → X) (t : ℝ) : X := h⁻¹ • ∫ r in t..t+h, u r

private abbrev W (X : Type) [NormedAddCommGroup X] := Lp X 2 (volume : Measure ℝ)

omit [NormedSpace ℝ X] in
private theorem on_interval {u : ℝ → X} (hu : MemLp u 2 volume) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  intervalIntegrable_iff.mpr <|
    ((hu.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc

private theorem integral_cont {u : ℝ → X} (hu : MemLp u 2 volume) (h : ℝ) :
    Continuous (fun t => ∫ r in t..t+h, u r) := by
  have c := intervalIntegral.continuous_primitive (on_interval hu) 0
  refine ((c.comp (continuous_id.add (continuous_const (y := h)))).sub c).congr ?_
  intro t
  exact intervalIntegral.integral_interval_sub_left (on_interval hu 0 (t+h)) (on_interval hu 0 t)

theorem avg_continuous {u : ℝ → X} (hu : MemLp u 2 volume) (h : ℝ) :
    Continuous (avg h u) :=
  continuous_const.smul (integral_cont hu h)

private def shift (f : W X) (r : ℝ) : W X :=
  Lp.compMeasurePreserving (fun t : ℝ => t+r) (measurePreserving_add_right volume r) f

omit [NormedSpace ℝ X] in
private theorem shift_cont (f : W X) : Continuous (shift f) := by
  let g : C(ℝ, C(ℝ, ℝ)) :=
    ContinuousMap.curry ⟨fun p : ℝ × ℝ => p.2+p.1,continuous_snd.add continuous_fst⟩
  have hg : ∀ r, MeasurePreserving (g r) (volume : Measure ℝ) volume :=
    fun r => measurePreserving_add_right volume r
  exact (continuous_const (y := f)).compMeasurePreservingLp g.continuous hg (by norm_num)

omit [NormedSpace ℝ X] in
private theorem shift_zero (f : W X) : shift f 0 = f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume (0 : ℝ))).trans ?_
  filter_upwards with x
  simp

private theorem probe_bound (x : ℝ) :
    ∃ C : ℝ, ∀ f : W X, ‖∫ t in (0:ℝ)..x, f t‖ ≤ C * ‖f‖ := by
  have fin : (volume : Measure ℝ) (uIoc (0:ℝ) x) ≠ ⊤ := measure_Ioc_lt_top.ne
  let e := indicatorConstLp 2 measurableSet_uIoc fin (1 : ℝ)
  refine ⟨‖e‖,fun f => ?_⟩
  let a := (Lp.memLp f).norm.toLp (fun t => ‖f t‖)
  have an : ‖a‖ = ‖f‖ := by
    unfold a
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.memLp f).norm.coeFn_toLp.symm),
    ← L2.inner_indicatorConstLp_one measurableSet_uIoc fin]
  exact (Real.le_norm_self _).trans ((norm_inner_le_norm (𝕜:=ℝ) e a).trans_eq (by rw [an]))

private theorem probe (x : ℝ) :
    ∃ J : W X →L[ℝ] X, ∀ f, J f = ∫ t in (0:ℝ)..x, f t := by
  let J : W X →ₗ[ℝ] X := {
    toFun := fun f => ∫ t in (0:ℝ)..x, f t
    map_add' := by
      intro f g
      rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (Lp.coeFn_add f g))]
      exact intervalIntegral.integral_add (on_interval (Lp.memLp f) 0 x)
        (on_interval (Lp.memLp g) 0 x)
    map_smul' := by
      intro c f
      rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (Lp.coeFn_smul c f))]
      exact intervalIntegral.integral_smul c f }
  obtain ⟨C,hC⟩ := probe_bound (X:=X) x
  exact ⟨J.mkContinuous C hC, fun _ => rfl⟩

private theorem iterated {u : ℝ → X} (hu : MemLp u 2 volume) (x h : ℝ) :
    (∫ r in (0:ℝ)..h, ∫ t in r..r+x, u t) =
      ((∫ t in (0:ℝ)..h+x, ∫ r in (0:ℝ)..t, u r) -
        (∫ t in (0:ℝ)..x, ∫ r in (0:ℝ)..t, u r)) -
          (∫ t in (0:ℝ)..h, ∫ r in (0:ℝ)..t, u r) := by
  let U := fun t => ∫ r in (0:ℝ)..t, u r
  have c : Continuous U := intervalIntegral.continuous_primitive (on_interval hu) 0
  have eq (r : ℝ) : (∫ t in r..r+x, u t) = U (r+x) - U r :=
    (intervalIntegral.integral_interval_sub_left (on_interval hu 0 (r+x))
      (on_interval hu 0 r)).symm
  have c' : Continuous (fun r => U (r+x)) := c.comp (continuous_id.add continuous_const)
  simp_rw [eq]
  rw [intervalIntegral.integral_sub (c'.intervalIntegrable 0 h) (c.intervalIntegrable 0 h),
    intervalIntegral.integral_comp_add_right U x, zero_add,
    ← intervalIntegral.integral_interval_sub_left (c.intervalIntegrable 0 (h+x))
      (c.intervalIntegrable 0 x)]

variable [CompleteSpace X]

private def moving (f : W X) (h : ℝ) : W X := ∫ r in (0:ℝ)..h, shift f r

private theorem moving_test (f : W X) (h x : ℝ) :
    (∫ t in (0:ℝ)..x, moving f h t) = ∫ t in (0:ℝ)..x, ∫ r in t..t+h, f r := by
  obtain ⟨J,hJ⟩ := probe (X:=X) x
  have trans (r : ℝ) : J (shift f r) = ∫ t in r..r+x, f t := by
    rw [hJ, shift, intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume r)))]
    change (∫ t in (0:ℝ)..x, f (t+r)) = _
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm x r]
  rw [← hJ, moving, ← J.intervalIntegral_comp_comm ((shift_cont f).intervalIntegrable 0 h)]
  simp_rw [trans]
  rw [iterated (Lp.memLp f) x h, iterated (Lp.memLp f) h x, add_comm x h]
  abel

private theorem moving_ae (f : W X) (h : ℝ) :
    ⇑(moving f h) =ᵐ[volume] fun t => ∫ r in t..t+h, f r := by
  have c := integral_cont (Lp.memLp f) h
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    ((Lp.memLp (moving f h)).locallyIntegrable (by norm_num))] with t ht
  specialize ht 0
  simp_rw [moving_test] at ht
  exact ht.unique (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt)

private theorem moving_lim (f : W X) :
    Tendsto (fun h : ℝ => h⁻¹ • moving f h) (𝓝[>] 0) (𝓝 f) := by
  have c := shift_cont f
  have hd : HasDerivAt (moving f) (shift f 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 0)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  rw [shift_zero] at hd
  have h0 : moving f 0 = 0 := intervalIntegral.integral_same
  refine (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.congr' ?_
  filter_upwards with h
  simp [slope, h0]

variable {u : ℝ → X} {h : ℝ}

private theorem moving_avg (hu : MemLp u 2 volume) (h : ℝ) :
    ⇑(h⁻¹ • moving (hu.toLp u) h) =ᵐ[volume] avg h u := by
  refine (Lp.coeFn_smul h⁻¹ (moving (hu.toLp u) h)).trans ?_
  filter_upwards [moving_ae (hu.toLp u) h] with t ht
  simp only [Pi.smul_apply, ht, avg]
  exact congrArg (h⁻¹ • ·) (intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae hu.coeFn_toLp))

/-- Time averaging preserves square integrability. -/
theorem avg_memLp (hu : MemLp u 2 volume) (_hh : 0 < h) :
    MemLp (avg h u) 2 volume :=
  (Lp.memLp _).ae_eq (moving_avg hu h)

/-- Strong convergence of forward time averages as the averaging window shrinks. -/
theorem avg_tendsto (hu : MemLp u 2 volume) :
    Tendsto (fun h => eLpNorm (avg h u - u) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  have lim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ u hu).mp (moving_lim (hu.toLp u))
  refine lim.congr' ?_
  filter_upwards with h
  exact eLpNorm_congr_ae ((moving_avg hu h).sub Filter.EventuallyEq.rfl)

/-- Sequential form in the Banach space of square-integrable time functions. -/
theorem avg_toLp (hu : MemLp u 2 volume) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hl : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (avg_memLp hu (hr n)).toLp _) atTop (𝓝 (hu.toLp u)) := by
  have hpos : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall hr⟩
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => avg_memLp hu (hr n)) u hu).mpr
    ((avg_tendsto hu).comp hpos)

end LengthGrowth.RotatingFront.Rows.Edge
