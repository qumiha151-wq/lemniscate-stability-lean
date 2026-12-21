import Migration.Carrier.JacobiPrimitive

/-! # A quantitative codimension-one inequality on the periodic cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

theorem both_parts (q : Function.Periodic V.v (2*π)) (j : V.jump = 0) :
    MonotoneOn (V.acc (V.u 0)) (Icc 0 π) ∧
    MonotoneOn (V.acc (V.u 0)) (Icc π (2*π)) := by
  have a : V.u π = V.u 0 := sub_eq_zero.mp j
  have b : V.u (2*π) = V.u 0 := by simpa only [zero_add] using V.pair_period q 0
  have e : k (2*π) = 0 := by simpa only [zero_add,k_zero] using k_period 0
  exact ⟨V.monotone k_zero k_pi rfl a (fun _ h => (k_first h).ne'),
    V.monotone k_pi e a b (fun _ h => (k_second h).ne)⟩

theorem sandwich (q : Function.Periodic V.v (2*π)) (j : V.jump = 0)
    (h : s ∈ Icc 0 (2*π)) :
    V.acc (V.u 0) 0 ≤ V.acc (V.u 0) s ∧ V.acc (V.u 0) s ≤ V.acc (V.u 0) (2*π) := by
  obtain ⟨l,r⟩ := V.both_parts q j
  have p := pi_pos.le
  have d : π ≤ 2*π := by linarith
  have i := left_mem_Icc.mpr p
  have v := right_mem_Icc.mpr p
  have w := left_mem_Icc.mpr d
  have u := right_mem_Icc.mpr d
  rcases le_total s π with h₁|h₁
  · exact ⟨l i ⟨h.1,h₁⟩ h.1,(l ⟨h.1,h₁⟩ v h₁).trans (r w u d)⟩
  exact ⟨(l i v p).trans (r w ⟨h₁,h.2⟩ h₁),r ⟨h₁,h.2⟩ u h.2⟩

theorem cost (q : Function.Periodic V.v (2*π)) (c : ℝ) :
    V.acc c (2*π) - V.acc c 0 = V.energy - stress*c^2*step := by
  have w : V.flux c (2*π) = V.flux c 0 := by simpa only [zero_add] using V.flux_period q c 0
  rw [acc,acc,w,intervalIntegral.integral_same,X_zero,energy,step]
  ring

theorem angle_constraint (q : Function.Periodic V.v (2*π)) (j : V.jump = 0) :
    stress * (V.u 0)^2 * step ≤ V.energy := by
  have e := (V.sandwich q j (left_mem_Icc.mpr (mul_pos two_pos pi_pos).le)).2
  exact sub_nonneg.mp ((V.cost q (V.u 0)) ▸ (sub_nonneg.mpr e) : 0 ≤ V.energy - _)

theorem negative_jump (q : Function.Periodic V.v (2*π)) (h : V.energy < 0) :
    V.jump ≠ 0 := fun j => (h.not_ge ((mul_nonneg
      (mul_nonneg stress_pos.le (sq_nonneg _)) step_pos.le).trans (V.angle_constraint q j)))

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.angle_constraint
#print axioms MigrationGeometry.Carrier.Jet.negative_jump
