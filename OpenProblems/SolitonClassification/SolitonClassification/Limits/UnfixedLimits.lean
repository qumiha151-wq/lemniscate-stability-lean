import SolitonClassification.Limits.FrozenPrimitive

/-! # A locally negligible derivative gives vanishing increments at moving endpoints -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Averaging
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {f : ι → ℝ → E}

theorem Flat.moving {x : ℝ} (a : Flat l f x) {y : ι → ℝ} (b : Tendsto y l (𝓝 x)) :
    Tendsto (fun n => f n (y n)-f n x) l (𝓝 0) := by
  obtain ⟨q,v,u,i,h⟩ := a
  obtain ⟨r,p,j⟩ := control_near zero_lt_one i h
  have k : Tendsto (fun n => (f n-q n) (y n)-(f n-q n) x) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp b)
    filter_upwards [j,b.eventually (Metric.ball_mem_nhds x p)] with n g w
    simpa only [one_mul] using g x (y n) (by simpa using p) w
  have d := ((u x).comp (tendsto_id.prodMk b)).sub
    ((u x).comp (tendsto_id.prodMk tendsto_const_nhds))
  rw [sub_zero] at d
  simpa only [add_zero,Pi.sub_apply,Function.comp_def,id_eq,sub_sub_sub_comm
      (f _ _) (q _ _),sub_add_cancel] using k.add d

theorem fixed_le (a : ∀ x, Flat l f x) {s t : ℝ} (i : s≤t) :
    Tendsto (fun n => f n t-f n s) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [Metric.tendsto_nhds]
  intro ε e
  have j : 0<t-s+1 := by linarith
  let δ := ε/2/(t-s+1)
  have p : 0<δ := by unfold δ;positivity
  have v : δ*(t-s+1)=ε/2 := div_mul_cancel₀ _ j.ne'
  filter_upwards [glue i (fun x _ => (a x).local_control p) (ε/2) (by positivity)] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  linarith only [v,h,p]

theorem fixed (a : ∀ x, Flat l f x) (s t : ℝ) :
    Tendsto (fun n => f n t-f n s) l (𝓝 0) := by
  rcases le_total s t with h|h
  · exact fixed_le a h
  simpa only [neg_sub,neg_zero] using (fixed_le a h).neg

theorem varying (a : ∀ x, Flat l f x) {u v : ι → ℝ} {s t : ℝ}
    (i : Tendsto u l (𝓝 s)) (j : Tendsto v l (𝓝 t)) :
    Tendsto (fun n => f n (v n)-f n (u n)) l (𝓝 0) := by
  have d := (((a t).moving j).add (fixed a s t)).sub ((a s).moving i)
  rw [add_zero,sub_zero] at d
  exact d.congr fun n => by abel

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.Flat.moving
#print axioms ClosedSimilarity.Limits.Selected.Averaging.fixed
#print axioms ClosedSimilarity.Limits.Selected.Averaging.varying
