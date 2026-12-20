import LengthGrowth.Inflections.FixedSolution

/-! # A pointwise derivative bound with a harmless factor of the interval length -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open Edge Matching Quarter Corrector

variable {a : Profile} {R D η K M N J ρ F T : ℝ} {g : Forcing}
variable (S : ReadFamily a R D η K M N J ρ F T)

theorem slope_bound {L x : ℝ} (f : H) (h : 1 ≤ L) (i : x ∈ Icc 0 L) :
    |readSlope L f x| ≤ L * ‖f‖ := by
  unfold readSlope
  rw [min_eq_left i.2]
  have e := read_holder f x L
  rw [max_eq_left i.1,max_eq_left (zero_le_one.trans h),
    abs_of_nonpos (sub_nonpos.mpr i.2)] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith [i.1]⟩

theorem derivative_decay (h : readBall a R D η K M N J ρ g) :
    ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ x ∈ Icc 0 (lengthAt R a.w t),
      |S.ux g t x| ≤ lengthAt R a.w t * (B * Real.exp (-η*t)) := by
  let P := S.init.P
  let b := 2*K*(‖g‖ + |Join.position R (truncated a R)| / Real.sqrt R)
  let d := (M+(1+|S.init.C|)*N) * (‖P.z g‖ / R)
  refine ⟨b+d,?_⟩
  intro t ht x hx
  let L := lengthAt R a.w t
  have j := S.domain.bounds S.init.modes
  have l : 1 ≤ L := j.long.trans (length_min j.forward R t)
  have i : ‖P.U g t 2‖ ≤ b := by
    apply (norm_le_pi_norm (P.U g t) 2).trans
    have q := P.bound g (S.domain.small h) t
    exact (show ‖P.U g t‖ ≤ ‖P.Y g‖ + ‖P.U g t‖ + ‖P.z g‖ / Real.sqrt R by
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))).trans q
  have u := (slope_bound (P.U g t 2) l hx).trans
    (mul_le_mul_of_nonneg_left i (zero_le_one.trans l))
  have e := j.modes.mode_point j.long j.slow j.mass j.circle S.init.C (P.z g)
    ht 1 (by decide) x
  have w := e.trans (le_mul_of_one_le_left ((abs_nonneg _).trans e) l)
  change |Real.exp _ * readSlope L (P.U g t 2) x + Join.modeJet _ _ _ _ _ (P.z g) 1 t x| ≤ _
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left u (Real.exp_pos (-η*t)).le) w).trans
  change Real.exp _ * (L*b) + L*(d*Real.exp _) ≤ L*((b+d)*Real.exp _)
  exact le_of_eq (by ring)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.slope_bound
#print axioms LengthGrowth.Inflections.derivative_decay
