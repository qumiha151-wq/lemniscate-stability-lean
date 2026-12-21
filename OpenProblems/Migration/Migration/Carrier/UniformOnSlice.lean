import Migration.Carrier.FrozenDerivative

/-! # Joint continuity gives continuous maxima and integrals throughout a compact cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [TopologicalSpace E] {K : Set E} {f : E → ℝ} {g : ℝ → E → ℝ}
  {s : E} {M d : ℝ}

theorem uniform_strip (h : IsCompact K) (c : Continuous (Function.uncurry g))
    (t : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ x in 𝓝 t, ∀ s ∈ K, |g x s - g t s| < ε := by
  have u : ∀ᶠ x in 𝓝 (0:ℝ), ∀ s ∈ K, |g (t+x) s - g t s| < ε := by
    apply slice h
    intro s _
    have j : Continuous (fun z : ℝ × E => |g (t+z.1) z.2 - g t z.2|) :=
      ((c.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).sub
        (c.comp (continuous_const.prodMk continuous_snd))).abs
    exact j.continuousAt.eventually (gt_mem_nhds (by simpa using p))
  have a : Tendsto (fun x => x-t) (𝓝 t) (𝓝 0) := by
    have r := (show Tendsto id (𝓝 t) (𝓝 t) from tendsto_id).sub (tendsto_const_nhds (x := t))
    rw [sub_self] at r
    exact r
  filter_upwards [a.eventually u] with x k
  simpa only [add_sub_cancel] using k

theorem peak_cont (h : IsCompact K) (i : K.Nonempty) (c : Continuous (Function.uncurry g)) :
    Continuous (peak K g) := by
  have m (t : ℝ) : ∃ s ∈ K, peak K g t = g t s ∧ ∀ r ∈ K, g t r ≤ peak K g t := by
    have u : Continuous (g t) := c.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x,v,j⟩ := h.exists_isMaxOn i u.continuousOn
    have e : peak K g t = g t x :=
      IsGreatest.csSup_eq ⟨mem_image_of_mem _ v,by rintro _ ⟨r,w,rfl⟩; exact j w⟩
    exact ⟨x,v,e,fun r w => (j w).trans_eq e.symm⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨x,u,j,v⟩ := m t
  filter_upwards [uniform_strip h c t e] with s k
  obtain ⟨y,w,l,b⟩ := m s
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_lt.mp (k x u)).1,(abs_lt.mp (k y w)).2,b x u,v y w]

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.uniform_strip
#print axioms MigrationGeometry.Carrier.peak_cont
