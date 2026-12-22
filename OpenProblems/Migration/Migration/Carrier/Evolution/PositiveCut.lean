import Migration.Carrier.Evolution.SmoothIntegral

/-! # A smooth reciprocal agreeing with the ordinary inverse above a positive threshold -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ}

def safe (d z : ℝ) := z / (z^2 + expNegInvGlue (d^2-z^2))

theorem smooth_glue : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff

theorem safe_smooth (p : 0 < d) : ContDiff ℝ ∞ (safe d) := by
  have a : ContDiff ℝ ∞ (fun z : ℝ => z^2) := contDiff_id.pow 2
  apply contDiff_id.div (a.add (smooth_glue.comp (contDiff_const.sub a)))
  intro z
  apply ne_of_gt
  change 0 < z^2 + expNegInvGlue (d^2-z^2)
  by_cases h : z = 0
  · rw [h]
    simpa using expNegInvGlue.pos_of_pos (sq_pos_of_pos p)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (expNegInvGlue.nonneg _)

theorem safe_eq (p : 0 < d) (a : d ≤ x) : safe d x = x⁻¹ := by
  have h := p.trans_le a
  rw [safe,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ p.le a 2)),add_zero]
  field_simp

def decayProfile (d : ℝ) (q : ℝ × ℝ) :=
  Real.exp (q.2 - d) * expNegInvGlue (q.1 * safe d (q.2-d))

theorem smooth_decay (p : 0 < d) : ContDiff ℝ ∞ (decayProfile d) := by
  have a : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.2-d) := contDiff_snd.sub contDiff_const
  exact a.exp.mul (smooth_glue.comp (contDiff_fst.mul ((safe_smooth p).comp a)))

theorem decay_eq (p : 0 < d) (b : 2*d ≤ x) (h : 0 ≤ r) :
    Real.exp (-r*x) = Real.exp (-d*r) * decayProfile d ((1+r)⁻¹,x) := by
  have a : d ≤ x-d := by linarith
  have j := p.trans_le a
  unfold decayProfile
  simp only [safe_eq p a,expNegInvGlue,if_neg (not_le.mpr
    (show 0 < (1+r)⁻¹ * (x-d)⁻¹ by positivity)),mul_inv_rev,inv_inv,← Real.exp_add]
  congr 1
  ring

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.safe_smooth
#print axioms MigrationGeometry.Carrier.Evolution.safe_eq
#print axioms MigrationGeometry.Carrier.Evolution.smooth_decay
#print axioms MigrationGeometry.Carrier.Evolution.decay_eq
