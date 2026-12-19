import SolitonClassification.Limits.MeasuredSpeed

/-! # Every arc loses at least its resting time and the oscillation deficit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem projection_le (l : s≤t) {v : ℂ} (u : ‖v‖≤1) :
    inner ℝ (Y t-Y s) v ≤ ∫ x in s..t, chainSpeed Y W x := by
  let f x := inner ℝ (Y x) v
  have j (y : ℂ) : |inner ℝ y v| ≤ ‖y‖ :=
    (abs_real_inner_le_norm y v).trans (mul_le_of_le_one_right (norm_nonneg _) u)
  have b : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    unfold f
    rw [←inner_sub_left]
    exact (j _).trans (by rw [←dist_eq_norm_sub];exact a.chord _ _)
  have d : AbsolutelyContinuousOnInterval f s t :=
    b.lipschitzOnWith.absolutelyContinuousOnInterval
  have k : deriv f ≤ᵐ[volume] chainSpeed Y W := by
    filter_upwards [a.y_lip.ae_differentiableAt_real,a.velocity_norm] with x g w
    rw [(inner_rate g.hasDerivAt v).deriv,←w]
    exact (le_abs_self _).trans (j _)
  rw [inner_sub_left]
  exact d.integral_deriv_eq_sub.symm.le.trans
    (intervalIntegral.integral_mono_ae l d.intervalIntegrable_deriv (a.path_length l).1 k)

theorem displacement (l : s≤t) : dist (Y s) (Y t) ≤ ∫ x in s..t, chainSpeed Y W x := by
  rw [dist_comm,dist_eq_norm_sub]
  let z := Y t-Y s
  by_cases u : z=0
  · have b := a.projection_le l (v:=0) (by simp)
    change ‖z‖≤_
    simpa [u,show Y t-Y s=0 from u] using b
  have p := norm_pos_iff.mpr u
  let v := z/(‖z‖:ℂ)
  have j : ‖v‖=1 := by
    rw [show v=z/(‖z‖:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos p,div_self p.ne']
  apply le_trans _ (a.projection_le l j.le)
  change ‖z‖ ≤ inner ℝ z (z/(‖z‖:ℂ))
  rw [div_eq_inv_mul,←Complex.ofReal_inv,←Complex.real_smul,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact le_of_eq (by field_simp [p.ne'])

theorem deficit (l : s≤t) :
    volume.real (Ioc s t ∩ residual Y W) +
      (1-γ)*volume.real (Ioc s t ∩ crossingTimes W) ≤ t-s-dist (Y s) (Y t) := by
  have w := a.displacement l
  rw [(a.path_length l).2] at w
  linarith [a.time_split l]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.projection_le
#print axioms ClosedSimilarity.Limits.Chain.displacement
#print axioms ClosedSimilarity.Limits.Chain.deficit
