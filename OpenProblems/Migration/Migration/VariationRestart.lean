import Migration.VariationNative
import Migration.VariationTraceMap

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open AngularReality PhysicalModes
namespace AngleRecovery

variable {H : ℝ} {θ : ℝ → ℝ → ℝ}

def PhasePath.datum (p : PhasePath H θ) (v : ℝ) :=
  realData (θ v) (p.periodic v) (p.smooth v)

theorem PhasePath.datum_eq (p : PhasePath H θ)
    {k : ℝ} {ψ : ℝ → ℝ → ℝ} (q : PhasePath k ψ)
    {u v : ℝ} (a : θ u=ψ v) : p.datum u=q.datum v := by
  unfold datum
  apply Subtype.ext; funext n
  change (1+(n:ℝ)^2) • coeff (fun x => (θ u x:ℂ)) n =
    (1+(n:ℝ)^2) • coeff (fun x => (ψ v x:ℂ)) n
  rw [a]

theorem PhasePath.datum_bounded (p : PhasePath H θ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t∈Icc 0 H, ‖p.datum t‖ ≤ D := by
  rcases le_or_gt 0 H with pos|neg
  · obtain ⟨v,_,mv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pos)
      ((p.en_cont 1).add (p.en_cont 2)).continuousOn
    let K := max 1 (jetEn 1 (θ v)+jetEn 2 (θ v))
    have b : 1≤K := le_max_left ..
    have e (u : ℝ) (hu : u∈Icc 0 H) : jetEn 1 (θ u) ≤ K ∧ jetEn 2 (θ u) ≤ K := by
      have m : jetEn 1 (θ u)+jetEn 2 (θ u) ≤ K :=
        (mv hu).trans (le_max_right ..)
      constructor
      · linarith only [m,jetEn_nonneg 2 (θ u)]
      · linarith only [m,jetEn_nonneg 1 (θ u)]
    exact ⟨_,add_nonneg (norm_nonneg _) (spectrumCost_nonneg b pos),
      fun _ hu => p.spectral_bound b e hu⟩
  · exact ⟨0,le_rfl,fun _ a => absurd (a.1.trans a.2) neg.not_ge⟩

theorem shifted_trace (a : ℝ) {h : ℝ} (x : Spectrum h) (t : Icc (0:ℝ) h) :
    dataAt t (shiftSpectrum a x)=shiftData a (dataAt t x) := by
  apply Subtype.ext;funext n
  change dataAt t (shiftSpectrum a x) n = shiftData a (dataAt t x) n
  rw [dataAt_apply,shiftSpectrum_apply,shiftData_apply,dataAt_apply]

/-- Read any restart of a genuine trajectory from the same smooth local
map. The spatial parameter can be supplied as a phase shift on the data. -/
theorem PhasePath.step_data (p : PhasePath H θ) {D : ℝ} (S : LaunchStep D)
    {v : ℝ} (hv : v∈Icc 0 H) (a : ℝ) (b : ‖shiftData a (p.datum v)‖<D+1)
    (t : Icc (0:ℝ) S.h) (ht : v+t ≤ H) :
    tracePath (S.solve (shiftData a (p.datum v))) t = shiftData a (p.datum (v+t)) := by
  rw [shiftData_norm] at b
  obtain ⟨q,start,realV⟩ := actual_step S (p.periodic v) (p.smooth v) b
  have e := p.restart_unique q hv start.symm
    (t:=(t:ℝ)) ⟨t.property.1,by linarith only [ht]⟩ t.property
  rw [S.solve_shift b,tracePath_apply,shifted_trace]
  exact congrArg (shiftData a)
    (dataAt_native S.pos _ realV t (p.periodic _) (p.smooth _) e).symm

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.datum_bounded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.step_data
