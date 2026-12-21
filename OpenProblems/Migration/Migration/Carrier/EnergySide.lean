import Migration.Carrier.BendingHessian

/-! # One smooth immersed variation simultaneously lowers energy and angular width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem lower_energy (h : Function.Periodic V.v (2*π)) (n : V.energy < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), V.bend t < stress * step := by
  have d := eventually_decreases (V.hessian h) n
  rw [(V.first_variation h).deriv] at d
  have j := ((V.regular_near h).eventually_nhds.mono fun _ a => (V.bend_d a).continuousAt)
  obtain ⟨b,r,u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {t | deriv V.bend t < 0 ∧ ContinuousAt V.bend t} ∈ 𝓝[>] (0:ℝ) from
      d.and (j.filter_mono nhdsWithin_le_nhds))
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b,r,?_⟩
  intro t k
  have a : StrictAntiOn V.bend (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x e
      rcases e.1.eq_or_lt with l|l
      · subst x
        exact (V.first_variation h).continuousAt.continuousWithinAt
      exact (u (show x ∈ Ioo 0 b from ⟨l,e.2.trans_lt k.2⟩)).2.continuousWithinAt
    rw [interior_Icc]
    exact fun x e => (u (show x ∈ Ioo 0 b from ⟨e.1,e.2.trans k.2⟩)).1
  exact (a (left_mem_Icc.mpr k.1.le) (right_mem_Icc.mpr k.1.le) k.1).trans_eq V.initial_energy

theorem one_side (h : V.Negative ground) (j : V.jump < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (V.graph t) ∧
      Function.Periodic (V.angle t) (2*π) ∧ Continuous (V.angle t) ∧
      (∀ s, V.graph t (s+2*π) = V.graph t s + step ∧ deriv (V.graph t) s ≠ 0) ∧
      width (V.angle t) < π ∧ V.bend t < V.bend 0 := by
  filter_upwards [V.decreasing_side h.per j,V.lower_energy h.per h.energy] with t a b
  exact ⟨V.graph_smooth h.smooth t,a.2.1,a.1,fun s => ⟨(a.2.2.2 s).1,(a.2.2.2 s).2.1⟩,
    a.2.2.1,b.trans_eq V.initial_energy.symm⟩

theorem ground_perturbation : ∃ W : Jet, W.Negative ground ∧ mass W.v = 1 ∧
    W.jump < 0 ∧ HasDerivAt W.bend 0 0 ∧ HasDerivAt (deriv W.bend) ground 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), width (W.angle t) < π ∧ W.bend t < stress * step := by
  obtain ⟨_,W,h,_,_,u,n,_⟩ := ground_state
  have e : W.energy = ground := by
    change moment W.v W.J = ground
    rw [eigen_moment h.eqn,show moment W.v W.v = 1 from u,mul_one]
  exact ⟨W,h,u,n,W.first_variation h.per,(W.hessian h.per).congr_deriv e,
    (W.lower_width h.per n).and (W.lower_energy h.per h.energy)⟩

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.one_side
#print axioms MigrationGeometry.Carrier.Jet.ground_perturbation
