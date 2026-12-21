import Migration.Carrier.NegativeCone

/-! # Uniform convergence follows directly from index one -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}
variable {A : ℕ → Jet} {f : ℝ → ℝ}

structure Maximizing (A : ℕ → Jet) : Prop where
  unit : ∀ n, (A n).UnitField
  tend : Tendsto (fun n => (A n).deficit) atTop (𝓝 0)

theorem Maximizing.close (h : Maximizing A) {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ s, dist ((A m).v s) ((A n).v s) < ε := by
  obtain ⟨η,p,d⟩ := close_fields ε e
  obtain ⟨N,b⟩ := eventually_atTop.1 (h.tend.eventually (gt_mem_nhds p))
  exact ⟨N,fun m u n v => d _ _ (h.unit m) (h.unit n) (b m u) (b n v)⟩

theorem Maximizing.uniform (h : Maximizing A) :
    ∃ f, TendstoUniformly (fun n => (A n).v) f atTop := by
  have j (s : ℝ) : CauchySeq (fun n => (A n).v s) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨N,d⟩ := h.close e
    exact ⟨N,fun m u n v => d m u n v s⟩
  choose f r using fun s => cauchySeq_tendsto_of_complete (j s)
  refine ⟨f,Metric.tendstoUniformly_iff.mpr fun ε e => ?_⟩
  obtain ⟨N,b⟩ := h.close (half_pos e)
  filter_upwards [eventually_ge_atTop N] with n v s
  refine lt_of_le_of_lt ?_ (half_lt_self e)
  apply le_of_tendsto ((r s).dist (tendsto_const_nhds (x := (A n).v s)))
  filter_upwards [eventually_ge_atTop N] with m u
  exact (b m u n v s).le

theorem Maximizing.cont (h : Maximizing A)
    (r : TendstoUniformly (fun n => (A n).v) f atTop) :
    Continuous f ∧ Function.Periodic f (2*π) := by
  refine ⟨r.continuous (Eventually.frequently (Eventually.of_forall fun n => (A n).cv)),?_⟩
  intro s
  apply tendsto_nhds_unique (r.tendsto_at _)
  exact (r.tendsto_at s).congr' (Eventually.of_forall fun n => ((h.unit n).1.per s).symm)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.Maximizing.uniform
#print axioms MigrationGeometry.Carrier.Jet.Maximizing.cont
