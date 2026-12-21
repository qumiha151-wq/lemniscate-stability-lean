import Migration.Carrier.UniformMass

/-! # No loss of normalization in the variational limit -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}
variable {A : ℕ → Jet} {f : ℝ → ℝ}

theorem Maximizing.energy_limit (h : Maximizing A) :
    Tendsto (fun n => (A n).energy) atTop (𝓝 (-best)) := by
  have t := h.tend.sub (tendsto_const_nhds (x := best))
  rw [zero_sub] at t
  apply t.congr'
  exact Eventually.of_forall fun n => by
    change (A n).deficit - best = (A n).energy
    rw [deficit,(h.unit n).2.1]; ring

theorem Maximizing.nonzero (h : Maximizing A)
    (e : TendstoUniformly (fun n => (A n).v) f atTop) : f ≠ 0 := by
  intro i
  subst f
  have a := uniform_mass (f := 0) continuous_const (fun n => (A n).cv) e
  have v := h.energy_limit.pow 2
  have b : (-best)^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto v a
    apply Eventually.of_forall
    intro n
    have k := moment_sq (A n).cv (A n).cJ
    rw [(h.unit n).2.1,mul_one] at k
    change (A n).energy^2 ≤ mass (fun s => (0:ℝ) - (A n).v s)
    simp only [zero_sub,mass,moment,neg_mul_neg]
    exact k
  nlinarith [best_pos]

theorem Maximizing.preimage (h : Maximizing A)
    (e : TendstoUniformly (fun n => (A n).v) f atTop) :
    ∃ W : Jet, W.Centered ∧ W.J = f := by
  obtain ⟨c,q⟩ := h.cont e
  have b : Balanced f :=
    ⟨moment_limit c (fun n => (A n).cv) e ty_cont (fun n => (h.unit n).1.orth.1),
      moment_limit c (fun n => (A n).cv) e tx_cont (fun n => (h.unit n).1.orth.2)⟩
  obtain ⟨W,_,u,m,d⟩ := inverse_solves c q b
  exact ⟨W,⟨u,m⟩,d⟩

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.Maximizing.nonzero
#print axioms MigrationGeometry.Carrier.Jet.Maximizing.preimage
