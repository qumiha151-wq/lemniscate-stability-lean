import Migration.Carrier.PeakDerivative

/-! # Locations of both extremal angles, including the repeated endpoint -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def cell := Icc (0:ℝ) (2*π)

theorem cell_compact : IsCompact cell := isCompact_Icc
theorem left_mem : (0:ℝ) ∈ cell := ⟨le_rfl,period_pos.le⟩
theorem middle_mem : π ∈ cell := ⟨pi_pos.le,by linarith [pi_pos]⟩

theorem vertical_points {s : ℝ} (u : s ∈ cell) (e : cos (heading s) = 0) :
    s = 0 ∨ s = π ∨ s = 2*π := by
  rw [heading_cos,tx,div_eq_zero_iff] at e
  have z := sq_eq_zero_iff.mp (e.resolve_right (mul_pos two_pos stress_pos).ne')
  obtain h|h := u.1.eq_or_lt
  · exact .inl h.symm
  rcases lt_trichotomy s π with a|a|a
  · exact False.elim ((k_first ⟨h,a⟩).ne' z)
  · exact .inr (.inl a)
  rcases u.2.eq_or_lt with b|b
  · exact .inr (.inr b)
  exact False.elim ((k_second ⟨a,b⟩).ne z)

@[simp] theorem heading_end : heading (2*π) = -π/2 := by
  simpa only [zero_add,heading_zero] using heading_period 0

theorem theta_max {s : ℝ} (u : s ∈ cell) (e : heading s = π/2) : s = π := by
  rcases vertical_points u (by rw [e,cos_pi_div_two]) with rfl|rfl|rfl
  · rw [heading_zero] at e; linarith [pi_pos]
  · rfl
  rw [heading_end] at e; linarith [pi_pos]

theorem theta_min {s : ℝ} (u : s ∈ cell) (e : heading s = -π/2) : s = 0 ∨ s = 2*π := by
  rcases vertical_points u (by rw [e,neg_div,cos_neg,cos_pi_div_two]) with rfl|rfl|rfl
  · exact .inl rfl
  · rw [heading_pi] at e; linarith [pi_pos]
  exact .inr rfl

def width (f : ℝ → ℝ) :=
  sSup ((fun z : ℝ × ℝ => f z.1 - f z.2) '' (cell ×ˢ cell))

theorem width_wave : width heading = π := by
  have u : heading π - heading 0 = π := by rw [heading_pi,heading_zero]; ring
  refine IsGreatest.csSup_eq ⟨⟨(π,0),⟨middle_mem,left_mem⟩,u⟩,?_⟩
  rintro _ ⟨z,_,rfl⟩
  linarith [(heading_bounds z.1).2,(heading_bounds z.2).1]

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.theta_max
#print axioms MigrationGeometry.Carrier.theta_min
#print axioms MigrationGeometry.Carrier.width_wave
