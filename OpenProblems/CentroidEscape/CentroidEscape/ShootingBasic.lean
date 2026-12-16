import CentroidEscape.ResidualFlow
import CentroidEscape.WeightedDerivatives

/-! Common definitions for the ODE and its tube. The analytic and grid
    proofs can use the same solution without importing each other. -/
namespace CentroidEscape
noncomputable section
open Set Real Filter
open scoped Topology NNReal
set_option backward.isDefEq.respectTransparency false

def innerWeightedTube : Set WeightedState :=
  {a | ∀ i : Fin 7, i ≠ 6 → |a i| ≤ tubeRadius i-1/2000}

lemma innerWeightedTube_subset : innerWeightedTube ⊆ weightedTube := by
  intro a ha i hi
  linarith [ha i hi]

def shootingFlow (T : ℝ) (hT : 0 ≤ T) (t : ℝ) (a : WeightedState) : WeightedState :=
  (exists_ode_on_finite_interval clippedField 8 2 a T hT
    clippedField_lipschitz clippedField_bound).choose t

lemma shootingFlow_zero (T : ℝ) (hT : 0 ≤ T) (a : WeightedState) :
    shootingFlow T hT 0 a = a :=
  (exists_ode_on_finite_interval clippedField 8 2 a T hT
    clippedField_lipschitz clippedField_bound).choose_spec.1

theorem shootingFlow_derivative (T : ℝ) (hT : 0 ≤ T) (a : WeightedState)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun r => shootingFlow T hT r a)
      (clippedField (shootingFlow T hT t a)) t :=
  (exists_ode_on_finite_interval clippedField 8 2 a T hT
    clippedField_lipschitz clippedField_bound).choose_spec.2 t ht

theorem shootingFlow_distance (T : ℝ) (hT : 0 ≤ T) (a b : WeightedState)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (shootingFlow T hT t a) (shootingFlow T hT t b) ≤ dist a b*exp (8*t) := by
  have he := approximate_step_error clippedField 8 0 t 0 ht.1 le_rfl
    (fun s => shootingFlow T hT s a) (fun s => shootingFlow T hT s b)
    (fun s => clippedField (shootingFlow T hT s b)) clippedField_lipschitz
    (fun r hr => (shootingFlow_derivative T hT a ⟨hr.1,hr.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun r hr => shootingFlow_derivative T hT a ⟨hr.1,hr.2.le.trans ht.2⟩)
    (fun r hr => (shootingFlow_derivative T hT b ⟨hr.1,hr.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun r hr => shootingFlow_derivative T hT b ⟨hr.1,hr.2.le.trans ht.2⟩)
    (fun r _ => by simp)
  simpa only [shootingFlow_zero, zero_mul, add_zero, sub_zero, NNReal.coe_ofNat] using he

theorem shootingFlow_initial_lipschitz (T : ℝ) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    LipschitzWith ⟨exp (8*t), (exp_pos _).le⟩ (shootingFlow T hT t) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist _ _ ≤ exp (8*t)*dist a b
  simpa only [mul_comm] using shootingFlow_distance T hT a b ht

theorem shootingFlow_time_lipschitz (T : ℝ) (hT : 0 ≤ T) (a : WeightedState) :
    LipschitzOnWith 2 (fun t => shootingFlow T hT t a) (Icc 0 T) := by
  apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (shootingFlow_derivative T hT a ht).hasDerivWithinAt)
  intro t _
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact clippedField_bound _

/-- Parameters are the original unweighted (a,b,L), and output is (y,u,v).
The factors 1/16, 4 and 64 implement the actual state weights. -/
def shootingInitial (p : Fin 3 → ℝ) : WeightedState := ![p 0,0,0,1/4,p 1/16,0,0]

def shootingProjection (z : WeightedState) : Fin 3 → ℝ := ![z 1,4*z 2,64*z 5]

def actualShootingMap (T : ℝ) (hT : 0 ≤ T) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  shootingProjection (shootingFlow T hT (p 2) (shootingInitial p))

theorem shootingInitial_lipschitz : LipschitzWith 1 shootingInitial := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have hp0 := norm_le_pi_norm (p-q) 0
  have hp1 := norm_le_pi_norm (p-q) 1
  fin_cases i <;> norm_num [shootingInitial, Pi.sub_apply, ← sub_div, norm_div] at * <;>
    linarith [norm_nonneg (p-q)]

theorem shootingProjection_lipschitz : LipschitzWith 64 shootingProjection := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 := weighted_coord_bound (a-b) 1
  have h2 := weighted_coord_bound (a-b) 2
  have h5 := weighted_coord_bound (a-b) 5
  simp only [Pi.sub_apply] at h1 h2 h5
  fin_cases i <;> norm_num [Pi.sub_apply, shootingProjection, ← mul_sub, Real.norm_eq_abs, abs_mul]
  all_goals nlinarith [norm_nonneg (a-b)]

end
end CentroidEscape

#print axioms CentroidEscape.shootingFlow_derivative
#print axioms CentroidEscape.shootingFlow_initial_lipschitz
