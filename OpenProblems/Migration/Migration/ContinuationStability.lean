import Migration.ContinuationDiffForce
import Migration.ContinuationSup
import Migration.ContinuationEnergyCap

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def amp (B t : ℝ) := Real.exp ((1+4*phaseBudget B)*t)

theorem amp_mono {B : ℝ} (hb : 1 ≤ B) : Monotone (amp B) := by
  have a := phaseBudget_nonneg (zero_le_one.trans hb)
  exact fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

variable {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}

/-- A bound in the fixed native clock. The two paths need neither the
same physical radius nor the same lifespan. -/
theorem PhasePath.stability (p : PhasePath h θ) (q : PhasePath k ψ)
    {t B : ℝ} (ht : t ∈ Icc 0 h) (ht' : t ∈ Icc 0 k) (hb : 1 ≤ B)
    (hf : ∀ u ∈ Icc 0 t, jetEn 1 (θ u)+jetEn 2 (θ u) ≤ B)
    (hg : ∀ u ∈ Icc 0 t, jetEn 1 (ψ u)+jetEn 2 (ψ u) ≤ B) :
    phaseEnergy (θ t-ψ t) ≤ amp B t * phaseEnergy (θ 0-ψ 0) := by
  unfold amp
  apply energy_control ht.1 (p.phaseEnergy_cont q)
  intro u hu
  have us := Ioo_subset_Icc_self hu
  obtain ⟨d,dd,le⟩ := p.difference_rate q (t:=u)
    ⟨hu.1,hu.2.trans_le ht.2⟩ ⟨hu.1,hu.2.trans_le ht'.2⟩
  have per : Function.Periodic (θ u-ψ u) period := fun x => by
    simp only [Pi.sub_apply,p.periodic u x,q.periodic u x]
  have bd := (nonlinear_difference hb (p.smooth u) (p.periodic u) (q.smooth u)
    (q.periodic u) (hf u us) (hg u us)).trans (mul_le_mul_of_nonneg_left
      (phaseEnergy_controls ((p.smooth u).sub (q.smooth u)) per)
      (phaseBudget_nonneg (zero_le_one.trans hb)))
  refine ⟨d,dd,?_⟩
  unfold phaseEnergy at bd ⊢
  linarith only [le,bd,jetEn_nonneg 2 (θ u-ψ u)]

theorem PhasePath.point_stability (p : PhasePath h θ) (q : PhasePath k ψ)
    {t B : ℝ} (ht : t ∈ Icc 0 h) (ht' : t ∈ Icc 0 k) (hb : 1 ≤ B)
    (hf : ∀ u ∈ Icc 0 t, jetEn 1 (θ u)+jetEn 2 (θ u) ≤ B)
    (hg : ∀ u ∈ Icc 0 t, jetEn 1 (ψ u)+jetEn 2 (ψ u) ≤ B) (x : ℝ) :
    (θ t x-ψ t x)^2 + (iteratedDeriv 1 (θ t) x-iteratedDeriv 1 (ψ t) x)^2 ≤
      3 * (amp B t * phaseEnergy (θ 0-ψ 0)) := by
  have per : Function.Periodic (θ t-ψ t) period := fun y => by
    simp only [Pi.sub_apply,p.periodic t y,q.periodic t y]
  have a := phase_sup_energy_three (f:=θ t-ψ t) ((p.smooth t).sub (q.smooth t)) per x
  rw [subtract_jet (p.smooth t) (q.smooth t)] at a
  exact a.trans (mul_le_mul_of_nonneg_left (p.stability q ht ht' hb hf hg) (by norm_num))

/-- Uniform stability up to a prescribed physical time, evaluated at equal
native times. The amplification depends only on the displayed initial bounds. -/
theorem PhasePath.horizon_stability (p : PhasePath h θ) (q : PhasePath k ψ)
    {r s E L Y T : ℝ} (hr : 0<r) (hs : 0<s) (he : 0≤E)
    (lr : r ≤ L) (ls : s ≤ L) (ir : jetEn 1 (θ 0) ≤ E*r) (is' : jetEn 1 (ψ 0) ≤ E*s)
    (yr : jetEn 2 (θ 0) ≤ Y) (ys : jetEn 2 (ψ 0) ≤ Y)
    {t : ℝ} (ht : t ∈ Icc 0 h) (ht' : t ∈ Icc 0 k)
    (tr : runTime r θ t ≤ T) (ts : runTime s ψ t ≤ T) :
    phaseEnergy (θ t-ψ t) ≤ amp (jetCeiling E L Y T) t * phaseEnergy (θ 0-ψ 0) :=
  p.stability q ht ht' (jetCeiling_ge ..)
    (p.jet_ceiling hr he lr ir yr ht tr) (q.jet_ceiling hs he ls is' ys ht' ts)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.point_stability
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.horizon_stability
