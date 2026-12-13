import Migration.SquareBound
import Migration.SquareReference
import Migration.SquareResponse
import Migration.HeightWeightChain

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}


/-- A condition on the geometry at a time slice. No launch derivative
appears in this condition. The rate controls a squared norm. -/
def Controls (Y : ℝ → ℂ) (rate : ℝ) : Prop :=
  ∃ σ : ℝ, Nonempty (Square.Certificate Y σ) ∧ 2 ≤ rate * σ^4

open Evolution

theorem Evolution.rate_of_matrix (p : Evolution γ r f B A)
    (s c : ℝ) {u k₀ : ℝ} (hu : 0 < u)
    (matrix : Controls ((B s).position u) k₀) :
    2 * form B c s u ≤ k₀ * mass B c s u := by
  obtain ⟨σ,⟨q⟩,rate⟩ := matrix
  obtain ⟨sz,pz⟩ := p.response_slice s c hu
  have b : σ^4 * form B c s u ≤ mass B c s u :=
    q.bound ((B s).position_slice_smooth hu) ((B s).immersion u hu) (p.periodic s u hu) sz pz
  apply le_of_mul_le_mul_left _ (pow_pos q.pos 4)
  linarith only [mul_le_mul_of_nonneg_right rate (response_variation_nonneg B c s u),
    mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2)]

theorem FromLaunch.segment_of_matrix (p : FromLaunch γ r f B A)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    {t : ℝ → ℝ} (ct : ContinuousOn t (Ici 0)) (t0 : 0 ≤ t 0)
    (pos : ∀ s, 0 < s → 0 < t s) (sm : ContDiffOn ℝ ∞ t (Ioi 0))
    {S : ℝ} (hs : 0 < S)
    (bend : ∀ a ∈ Ioc 0 S, jetEn 1 (f a) ≤ 400^2 * r a)
    {L : ℝ → ℝ} (cl : ContinuousOn L (Icc 0 S))
    (dl : ∀ a ∈ Ioo 0 S, DifferentiableAt ℝ L a)
    (inc : ∀ a ∈ Ioo 0 S, 0 ≤ deriv L a)
    {P : ℝ → ℝ → ℝ}
    (cp : ∀ a ∈ Ioo 0 S, ContinuousOn (P a) (Icc 0 (t a)))
    (dp : ∀ a ∈ Ioo 0 S, ∀ u ∈ Ioo 0 (t a), DifferentiableAt ℝ (P a) u)
    (source : ∀ a ∈ Ioo 0 S, defectMass γ (deriv t a) a *
      Real.exp (P a (t a) - P a 0) ≤ (deriv L a)^2)
    (slices : ∀ a ∈ Ioo 0 S, ∀ u ∈ Ioo 0 (t a),
      Controls ((B a).position u) (deriv (P a) u)) :
    Segment ((B 0).position (t 0)) ((B S).position (t S)) (L S - L 0) :=
  p.segment_of_defect sb sf sr hr pf pg vel ct t0 pos sm hs bend cl dl inc cp dp source
    (fun a ha u hu => p.rate_of_matrix a _ hu.1 (slices a ha u hu))

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.rate_of_matrix
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.segment_of_matrix
