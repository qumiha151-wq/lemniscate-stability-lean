import Migration.LaurentElasticSymbol

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

theorem source_of_rms {p : Series} {b : ℝ} (hb : 0 < b)
    (small : (∫ t in (-1:ℝ)..1, timeEnergy p t)/2 ≤ b^2) :
    (∫ t in (-1:ℝ)..1, source p t) / 2 ≤ b := by
  have cs := source_cont p
  have ce := timeEnergy_cont p
  have a := intervalIntegral.integral_mono_on (f:=fun t => 2*b*source p t)
    (g:=fun t => timeEnergy p t+b^2) (μ:=volume) (by norm_num : (-1:ℝ) ≤ 1)
    ((continuous_const.mul cs : Continuous (fun t => (2*b)*source p t)).intervalIntegrable ..)
    ((ce.add continuous_const : Continuous (fun t => timeEnergy p t+b^2)).intervalIntegrable ..)
    (fun t _ => by
      nlinarith only [source_sq p t, sq_nonneg (source p t-b)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ce.intervalIntegrable (-1) 1)
      (continuous_const.intervalIntegrable (-1) 1),intervalIntegral.integral_const,
    smul_eq_mul] at a
  apply le_of_mul_le_mul_left _ hb
  linarith only [a,small]


/-- The average is charged at its original RMS. Only the instantaneous
load uses the inverse weight estimate. Both bounds apply to the same source. -/
theorem split_load {θ q : Series} {K : ℤ} (h : ℝ) (hk : 0≤K)
    (a : Box 16 K θ) (b : Box 16 K q) (c : CosinePath θ) (d : CosinePath q)
    {A : ℝ} (pos : 0<A)
    (rms : (∫ t in (-1:ℝ)..1, timeEnergy (elasticResidual h θ q) t)/2 ≤ A^2) :
    let p := elasticResidual h θ q
    Continuous (source p) ∧ (∫ t in (-1:ℝ)..1, source p t)/2 ≤ A ∧
    (∀ t, 0 ≤ source p t ∧ source p t ≤ 195*A) ∧
    ∀ (t : ℝ) (T : ℝ → ℂ), Continuous T → (∀ x, ‖T x‖=1) →
      let f := fun x => T x * value p (Real.arccos t) x
      MeanPrimitive f (centeredIntegral f) ∧
      ‖coeff f 0‖ ≤ source p t ∧ Real.sqrt (circleEnergy (centeredIntegral f)) ≤ source p t := by
  obtain ⟨ch,_,sup,full⟩ := elastic_budget h hk a b c d pos rms
  refine ⟨ch, source_of_rms pos rms, fun t =>
    ⟨(sup t).1,(sup t).2.trans_eq (by ring)⟩,?_⟩
  intro t T ct ut
  obtain ⟨pr,joint⟩ := full t T ct ut
  refine ⟨pr,le_of_sq_le_sq ?_ (source_nonneg _ _), (Real.sqrt_le_iff.mpr
    ⟨source_nonneg _ _, ?_⟩)⟩
  · exact (le_add_of_nonneg_right (energy_nonneg _)).trans joint
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans joint

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.split_load
