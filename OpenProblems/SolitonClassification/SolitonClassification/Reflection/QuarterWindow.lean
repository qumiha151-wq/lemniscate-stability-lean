import SolitonClassification.Reflection.PhysicalWindow

/-! # Uniform convergence of a measured support quadrant -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

open Axes
variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

omit s in
theorem extend {r : ℕ → ℝ} {l : ℝ} (h : Tendsto r atTop (𝓝 l)) :
    ∃ u : Data ℝ, u ⊤=l ∧ ∀ j : ℕ, u j=r j := by
  let f : Data ℝ := ⟨ENat.recTopCoe l r,continuous_index (by
    simpa only [ENat.recTopCoe_natCast,ENat.recTopCoe_top] using! h)⟩
  exact ⟨f,rfl,fun _ => rfl⟩

omit s in
theorem uniform_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Path E) :
    TendstoUniformlyOn (fun j : ℕ => slice Z j) (slice Z ⊤) atTop (Icc (0:ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε i
  filter_upwards [(fiber_limit Z).eventually (Metric.ball_mem_nhds _ i)] with j l t _
  have v : ‖fiber j Z-fiber ⊤ Z‖<ε := by rwa [←dist_eq_norm]
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt ((fiber j Z-fiber ⊤ Z).norm_coe_le_norm (clip t)) v

theorem quadrant :
    TendstoUniformlyOn (fun j => scene (P j) (X j)) (trace a) atTop (Icc (0:ℝ) 1) := by
  obtain ⟨Z,k,e⟩ := s.paths
  obtain ⟨u,v,w⟩ := extend (true_scale s)
  let F : Path ℂ := ⟨fun t => (u t.1:ℂ)*observe (Z t),
    (Complex.continuous_ofReal.comp (u.continuous.comp continuous_fst)).mul (observe_c.comp Z.continuous)⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_path F) ε i,
    relation s,e] with j h l o t b
  have d := h t b
  change dist ((u ⊤:ℂ)*observe (slice Z ⊤ t)) ((u j:ℂ)*observe (slice Z j t))<ε at d
  rw [v,Complex.ofReal_one,one_mul,k b,reference,observed s.ratio.1,w,←o] at d
  rw [scene_eq l,restrict (P j) b]
  exact d

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.uniform_path
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.quadrant
