import SolitonClassification.Limits.BoundedAngleLaw

/-! # The measured stress ratio and the phase mass on an entire bounded family -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem ratio_range {p : Profile} {δ B u : ℝ} (r : Returns δ B p u) (d : 0<δ) :
    stressRatio p∈Ioc (0:ℝ) 1 ∧ stressRatio p^2=p.minimumStress := by
  have i := d.trans_le r.floor
  obtain ⟨x,_,j,_⟩ := p.least_stress
  exact ⟨⟨Real.sqrt_pos.mpr i,Real.sqrt_le_one.mpr (j.symm.trans_le (p.slow_unit _))⟩,
    Real.sq_sqrt i.le⟩

theorem half_mass_formula (p : Profile) (u : ℝ) (b : turns p u≠0) :
    (waves p u:ℝ)*period/p.H-turns p u*(2*quarterMass (stressRatio p))=
      turns p u*period*massError p u := by
  have i := p.Hp
  have j := period_pos
  have k : (turns p u:ℝ)≠0 := by exact_mod_cast b
  rw [massError,observedMass,massRatio]
  field_simp

theorem bounded_turns {δ B : ℝ} (d : 0<δ) :
    ∃ R C : ℝ, 0<C ∧ ∀ p : Profile, R≤p.H → ¬p.TwoRoots → ∀ u, Returns δ B p u →
      (turns p u:ℝ)≤C := by
  by_contra t
  push Not at t
  choose p h r u m v using fun n : ℕ =>
    t (n:ℝ) (n+1) (by positivity)
  have i : Tendsto (fun n => (p n).H) atTop atTop :=
    tendsto_atTop_mono h tendsto_natCast_atTop_atTop
  obtain ⟨φ,Y,W,L,z,a,l,e,_⟩ := Returns.compact m d i
  obtain ⟨j,_,k⟩ := a.half_angle e l (fun n => (m _).lap)
    (fun _ => r _) (fun n x => d.trans_le ((m _).lower x))
  obtain ⟨n,b,g⟩ := ((read_turns k).and (z.tendsto_atTop.eventually (eventually_ge_atTop j))).exists
  have y := v (φ n)
  rw [Function.comp_apply] at b
  rw [b] at y
  exact y.not_ge (by linarith only [show (j:ℝ)≤φ n by exact_mod_cast g])

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.ratio_range
#print axioms ClosedSimilarity.Limits.Selected.half_mass_formula
#print axioms ClosedSimilarity.Limits.Selected.bounded_turns
