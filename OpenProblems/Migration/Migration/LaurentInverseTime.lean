import Migration.LaurentEndpointWeight

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

open Real

theorem endpoint_loss {m M : ℝ} (hm : 1≤m) (E : ℝ → ℝ) (ce : Continuous E)
    (pos : ∀ x, 0≤E x) (bound : ∀ x, E x ≤ M) :
    (∫ u in (0:ℝ)..π, E u) ≤ m * (∫ u in (0:ℝ)..π, E u*sin u) + M*(π/(2*m)) := by
  let G := fun u => E u - m * (E u * sin u)
  have cg : Continuous G := by unfold G; fun_prop
  have l : (∫ u in (0:ℝ)..π/2, G u) ≤ M*(π/(2*m))/2 := weighted_half hm E ce pos bound
  have r : (∫ u in (0:ℝ)..π/2, G (π-u)) ≤ M*(π/(2*m))/2 := by
    unfold G
    simp_rw [Real.sin_pi_sub]
    exact weighted_half hm (fun u => E (π-u)) (by fun_prop) (fun u => pos _) (fun u => bound _)
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,show π-π/2=π/2 by ring] at r
  have h := add_le_add l r
  rw [intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable ..)
    (cg.intervalIntegrable ..)] at h
  unfold G at h
  rw [intervalIntegral.integral_sub (g:=fun u => m*(E u*sin u)) (ce.intervalIntegrable ..)
      ((continuous_const.mul (ce.mul continuous_sin)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- Dependence on cos u, as in an ordinary Chebyshev path. -/
def CosineClock (p : Series) : Prop :=
  ∀ u, circleEnergy (value p u) = timeEnergy p (cos u)

theorem half_mass {p : Series} (clock : CosineClock p) :
    (∫ u in (0:ℝ)..π, circleEnergy (value p u)) = π * squareMass p := by
  let E := fun u => circleEnergy (value p u)
  have eq (u : ℝ) : E (2*π-u) = E u := by
    unfold E
    rw [clock,Real.cos_two_pi_sub,clock u]
  have a := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) E (2*π)
  simp_rw [eq] at a
  rw [show 2*π-π=π by ring, sub_zero] at a
  have z : (∫ u in (0:ℝ)..2*π, E u) = 2*π*squareMass p :=
    by
      rw [←torus_energy]
      unfold E Field.period
      field_simp [Real.pi_ne_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((slice_cont p).intervalIntegrable 0 π) ((slice_cont p).intervalIntegrable π (2*π)),←a] at z
  change (∫ u in (0:ℝ)..π, E u) = π * squareMass p
  linarith only [z]

theorem sine_weight {p : Series} (clock : CosineClock p) :
    (∫ u in (0:ℝ)..π, circleEnergy (value p u)*sin u) =
      ∫ t in (-1:ℝ)..1, timeEnergy p t := by
  have ev := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π) (f:=cos)
    (f':=fun u => -sin u) (fun u _ => Real.hasDerivAt_cos u)
    Real.continuous_sin.neg.continuousOn (timeEnergy_cont p)
  simp only [Real.cos_zero,Real.cos_pi,Function.comp_apply,mul_neg,
    intervalIntegral.integral_neg] at ev
  rw [intervalIntegral.integral_symm (b:=1) (a:=-1),neg_inj] at ev
  rw [←ev]
  exact intervalIntegral.integral_congr (fun u _ => congrArg (fun z : ℝ => z * sin u) (clock u))

/-- The price of passing from uniform time to the phase is linear in degree
for the squared energy. This also applies when the residual is identically zero. -/
theorem inverse_time_energy {p : Series} {J : ℕ} (clock : CosineClock p)
    (deg : ∀ k ∈ p.support, |k.1| ≤ (J:ℤ)) :
    π * squareMass p ≤ 4 * (2*(J:ℝ)+1) * ((∫ t in (-1:ℝ)..1, timeEnergy p t)/2) := by
  let m := 2*(J:ℝ)+1
  have hm : 1 ≤ m := by unfold m; simp
  have h := endpoint_loss hm _ (slice_cont p) (fun _ => energy_nonneg _) (slice_energy deg)
  have mp : 0<m := by linarith
  have e : m * squareMass p * (π/(2*m)) = π * squareMass p / 2 := by field_simp
  rw [half_mass clock,sine_weight clock,e] at h
  unfold m at h
  linarith only [h]

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.inverse_time_energy
