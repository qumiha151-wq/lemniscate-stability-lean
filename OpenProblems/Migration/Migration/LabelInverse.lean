import Migration.LabelClock

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes
set_option maxHeartbeats 1000000

/-- A continuous lift differing from the identity by a periodic function
attains every real value. -/
private theorem label_onto {T : ℝ → ℝ} (ct : Continuous T)
    (per : ∀ x, T (x+period) = T x + period) : Function.Surjective T := by
  have p : Function.Periodic (fun x => T x - x) period := by
    intro x
    dsimp only
    rw [per]
    ring
  obtain ⟨M,hM,bound⟩ :=
    (p.isBounded_of_continuous period_pos.ne' (ct.sub continuous_id)).exists_pos_norm_le
  have b (x : ℝ) : -M ≤ T x - x ∧ T x - x ≤ M :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using bound _ (mem_range_self x))
  intro y
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (a := y-M) (b := y+M) (by linarith)
    ct.continuousOn (show y ∈ Icc (T (y-M)) (T (y+M)) from
      ⟨by linarith [(b (y-M)).2], by linarith [(b (y+M)).1]⟩)
  exact ⟨x,hx⟩

/-- Smooth labels of constant speed, with one fixed origin in each period. -/
theorem labels {v : ℝ → ℝ → ℝ} (sm : ContDiff ℝ ∞ (Function.uncurry v))
    (pos : ∀ s x, 0 < v s x) (per : ∀ s, Function.Periodic (v s) period) :
    ∃ (r : ℝ → ℝ) (L : ℝ → ℝ → ℝ), ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ (Function.uncurry L) ∧
      (∀ s, 0 < r s) ∧ (∀ s, L s 0 = 0) ∧ (∀ s x, L s (x+period) = L s x+period) ∧
      (∀ s x, HasDerivAt (L s) (r s / v s (L s x)) x) ∧
      (∀ s, r s * period = ∫ x in (0:ℝ)..period, v s x) := by
  let A := fun s y => ∫ x in (0:ℝ)..y, v s x
  let r := fun s => A s period / period
  let T := fun s y => A s y / r s
  have cv (s : ℝ) : Continuous (v s) :=
    sm.continuous.comp (continuous_const.prodMk continuous_id)
  have sa : ContDiff ℝ ∞ (Function.uncurry A) := label_primitive sm
  have sr : ContDiff ℝ ∞ r :=
    (sa.comp (contDiff_id.prodMk (contDiff_const (c := period)))).div_const period
  have pr (s : ℝ) : 0 < r s := by
    apply div_pos _ period_pos
    exact intervalIntegral.integral_pos period_pos (cv s).continuousOn
      (fun x _ => (pos s x).le) ⟨0, ⟨le_rfl,period_pos.le⟩, pos s 0⟩
  have rp (s : ℝ) : r s * period = A s period := div_mul_cancel₀ _ period_pos.ne'
  have st : ContDiff ℝ ∞ (Function.uncurry T) :=
    sa.div (sr.comp contDiff_fst) (fun z => (pr z.1).ne')
  have dt (s y : ℝ) : HasDerivAt (T s) (v s y / r s) y := by
    have d : HasDerivAt (A s) (v s y) y :=
      intervalIntegral.integral_hasDerivAt_right ((cv s).intervalIntegrable 0 y)
        (cv s).stronglyMeasurable.stronglyMeasurableAtFilter (cv s).continuousAt
    exact d.div_const (r s)
  have dp (s y : ℝ) : 0 < deriv (T s) y := by
    rw [(dt s y).deriv]
    exact div_pos (pos s y) (pr s)
  have inc (s : ℝ) : StrictMono (T s) := strictMono_of_deriv_pos (dp s)
  have trans (s x : ℝ) : T s (x+period) = T s x + period := by
    have shift : A s (x+period) = A s x + A s period := by
      simpa only [A,zero_add] using
        (per s).intervalIntegral_add_eq_add 0 x (fun a b => (cv s).intervalIntegrable a b)
    unfold T
    rw [shift, add_div, ← rp s, mul_div_cancel_left₀ _ (pr s).ne']
  have onto (s : ℝ) : Function.Surjective (T s) :=
    label_onto (st.continuous.comp (continuous_const.prodMk continuous_id)) (trans s)
  let L := fun s => Function.invFun (T s)
  have inv (s x : ℝ) : T s (L s x) = x := Function.invFun_eq (f := T s) (onto s x)
  have sl := label_inverse_smooth (c := L) st inc dp inv
  refine ⟨r, L, sr, sl, pr, ?_, ?_, ?_, rp⟩
  · intro s
    apply (inc s).injective
    rw [inv]
    simp [T,A]
  · intro s x
    apply (inc s).injective
    rw [inv, trans, inv]
  · intro s x
    have cl : Continuous (L s) := sl.continuous.comp (continuous_const.prodMk continuous_id)
    rw [← inv_div]
    exact HasDerivAt.of_local_left_inverse cl.continuousAt (dt s (L s x))
      (div_pos (pos s _) (pr s)).ne' (Eventually.of_forall (inv s))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.labels

