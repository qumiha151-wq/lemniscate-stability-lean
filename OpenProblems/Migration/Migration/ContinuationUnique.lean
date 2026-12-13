import Migration.ContinuationStability
import Migration.ContinuationCanonical

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}

private theorem energy_max (p : PhasePath h θ) {t : ℝ} (ht : 0≤t) :
    ∃ B : ℝ, ∀ u ∈ Icc 0 t, jetEn 1 (θ u)+jetEn 2 (θ u) ≤ B := by
  obtain ⟨x,_,bd⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (((p.en_cont 1).add (p.en_cont 2)).continuousOn)
  exact ⟨_,fun _ hu => bd hu⟩

/-- Uniqueness in the periodic angle gauge, with no a priori bound and
without assuming that either path is a Picard fixed point. -/
theorem PhasePath.unique (p : PhasePath h θ) (q : PhasePath k ψ)
    (init : θ 0=ψ 0) {t : ℝ} (ht : t∈Icc 0 h) (hu : t∈Icc 0 k) :
    θ t = ψ t := by
  obtain ⟨L,left⟩ := energy_max p ht.1
  obtain ⟨R,right⟩ := energy_max q ht.1
  let B := max 1 (max L R)
  have hb : 1≤B := le_max_left ..
  have f (u : ℝ) (a : u∈Icc 0 t) := (left u a).trans ((le_max_left L R).trans (le_max_right 1 _))
  have g (u : ℝ) (a : u∈Icc 0 t) := (right u a).trans ((le_max_right L R).trans (le_max_right 1 _))
  have z : phaseEnergy (θ 0-ψ 0) = 0 := by
    rw [init,sub_self]
    simp [phaseEnergy,jetEn]
  funext x
  have b := p.point_stability q ht hu hb f g x
  rw [z,mul_zero,mul_zero] at b
  nlinarith only [b,sq_nonneg (iteratedDeriv 1 (θ t) x-iteratedDeriv 1 (ψ t) x)]

/-- Restarting at any native time gives exactly the future of the same solution. -/
theorem PhasePath.restart_unique (p : PhasePath h θ) (q : PhasePath k ψ)
    {a : ℝ} (ha : a ∈ Icc 0 h) (init : θ a = ψ 0)
    {t : ℝ} (ht : t ∈ Icc 0 (h-a)) (hu : t ∈ Icc 0 k) : θ (a+t) = ψ t := by
  have shift : PhasePath (h-a) (fun t => θ (a+t)) := by
    refine ⟨fun _ => p.smooth _,fun _ => p.periodic _,?_,?_⟩
    · intro j
      exact (p.joint j).comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
    · intro u iu x
      have v : a+u ∈ Ioo 0 h := ⟨add_pos_of_nonneg_of_pos ha.1 iu.1,
        by linarith only [iu.2]⟩
      have d := (p.rate _ v x).comp u ((hasDerivAt_id' u).const_add a)
      rw [mul_one] at d
      exact d
  exact shift.unique q (by simpa using init) ht hu

/-- Identical initial phase and metric force the same physical clock,
position and tangential speed in the canonical labels. -/
theorem PhasePath.canonical_unique (p : PhasePath h θ) (q : PhasePath k ψ)
    (init : θ 0=ψ 0) {r : ℝ} (hr : 0<r) {c d : ℝ → ℝ}
    (hc : NativeClock r h θ c) (hd : NativeClock r k ψ d)
    (γ : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc 0 (runTime r θ h)) (hu : t ∈ Icc 0 (runTime r ψ k)) :
    d t = c t ∧ mapX γ r ψ d t = mapX γ r θ c t ∧ mapA r ψ d t = mapA r θ c t := by
  rcases le_total h k with le|le
  · exact q.overlap hr (fun u a => q.unique p init.symm ⟨a.1,a.2.trans le⟩ a) hc hd γ ht hu
  obtain ⟨e,f,g⟩ := p.overlap hr (fun u a => p.unique q init ⟨a.1,a.2.trans le⟩ a) hd hc γ hu ht
  exact ⟨e.symm,f.symm,g.symm⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.unique
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.restart_unique
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.canonical_unique
