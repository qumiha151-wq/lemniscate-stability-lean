import SolitonClassification.Limits.RadialBridge

/-! # Uniform tangent convergence on compact radial subarcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Convergence.radial_uniform {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W)
    {K : Set ℝ} (k : IsCompact K)
    (z : ∀ x∈K, ∀ᶠ y in 𝓝 x, W y=0) (j : ∀ x∈K, 0<‖Y x‖) :
    TendstoUniformlyOn (fun n => (p n).slow.T) (deriv Y) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  by_contra h
  rw [not_eventually,frequently_atTop] at h
  push Not at h
  choose u hu x m b using h
  obtain ⟨t,i,r,hr,l⟩ := k.tendsto_subseq m
  have g := (a.tangent_limit (z t i) (j t i)).comp
    (((tendsto_atTop_mono hu tendsto_id).comp hr.tendsto_atTop).prodMk l)
  have v := (((Profile.full_trace a).smooth (z t i) (j t i)).tendsto.comp l).dist g
  rw [dist_self] at v
  exact e.not_ge (ge_of_tendsto v (Eventually.of_forall fun n => b (r n)))

theorem full_limit_law (p : ℕ → Profile) (h : Tendsto (fun n => (p n).H) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W,
      Convergence (fun n => (p (φ n)).slow) Y W ∧ FullTrace Y W ∧
      (Ellipse Y W ∨ Straight Y W) ∧
      ∀ (s t : ℝ), s<t → (∀ x∈Ioo s t, W x=0) → (∀ x∈Ioo s t, 0<‖Y x‖) →
        ∃ b : ℝ, ∃ v : ℂ, ‖v‖=1 ∧ b ∉ Ioo s t ∧ ∀ x ∈ Icc s t,
          Y x=(↑(x-b):ℂ)*v ∧ W x=0 := by
  obtain ⟨φ,i,Y,W,g⟩ := Profile.compact h
  have a := Profile.full_trace g
  refine ⟨φ,i,Y,W,g,a,a.toTrace.classify,fun s t l z j => ?_⟩
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr l
  simpa only [closure_Ioo l.ne] using a.radial_segment (convex_Ioo s t) isOpen_Ioo hx z j

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.radial_uniform
#print axioms ClosedSimilarity.Limits.full_limit_law
