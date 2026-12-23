import Migration.Carrier.TimeAlgebra.FourierProduct
import Migration.Carrier.HeatFourier.Superposition

/-! # Weighted products without logarithmic loss under separate integral bounds -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeAlgebra

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
variable {U V : ℝ → ℂ} {t : ℝ}
variable {A B A₁ B₁ : ℝ}

theorem compare_base (r : |x| ≤ 2 * |y|) (k : ℕ) (N : ℝ) :
    envelope k N y ≤ 2^(k+2) * envelope k N x := by
  simpa only [weight_zero] using compare (Nat.zero_le 2) r k N

theorem pointwise (p : 0≤A) (q : 0≤B)
    (a : ∀ ξ, ‖U ξ‖ ≤ A * envelope k N ξ) (b : ∀ η, ‖V η‖ ≤ B * envelope k N η)
    (ξ η : ℝ) :
    ‖U (ξ-η) * V η‖ ≤
      2^(k+2) * envelope k N ξ * (A*‖V η‖ + B*‖U (ξ-η)‖) := by
  have u := envelope_pos k N ξ
  rw [norm_mul]
  by_cases z : |ξ| ≤ 2 * |ξ-η|
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg q (norm_nonneg (U (ξ-η))))) (by positivity : 0≤2^(k+2) * envelope k N ξ))
    rw [←mul_assoc,mul_comm _ A]
    exact mul_le_mul_of_nonneg_right
      ((a _).trans (mul_le_mul_of_nonneg_left (compare_base z k N) p)) (norm_nonneg _)
  have r : |ξ| ≤ 2 * |η| := by linarith [abs_sub_abs_le_abs_sub ξ η]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg p (norm_nonneg (V η)))) (by positivity : 0≤2^(k+2) * envelope k N ξ))
  rw [mul_comm ‖U _‖,←mul_assoc,mul_comm _ B]
  exact mul_le_mul_of_nonneg_right
    ((b _).trans (mul_le_mul_of_nonneg_left (compare_base r k N) q)) (norm_nonneg _)

theorem improved (p : 0≤A) (q : 0≤B)
    (a : ∀ ξ, ‖U ξ‖ ≤ A * envelope k N ξ) (b : ∀ η, ‖V η‖ ≤ B * envelope k N η)
    (i : Integrable U) (j : Integrable V)
    (u : (∫ ξ, ‖U ξ‖) ≤ A₁) (v : (∫ ξ, ‖V ξ‖) ≤ B₁) (ξ : ℝ) :
    ‖combine U V ξ‖ ≤ 2^(k+2) * (A*B₁+B*A₁) * envelope k N ξ := by
  let C := 2^(k+2) * envelope k N ξ
  have m : Integrable (fun η => C * (A*‖V η‖ + B*‖U (ξ-η)‖)) :=
    ((j.norm.const_mul A).add ((i.norm.comp_sub_left ξ).const_mul B)).const_mul _
  rw [combine,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) normalization_bound).trans
  apply (norm_integral_le_of_norm_le m (Eventually.of_forall (pointwise p q a b ξ))).trans
  rw [integral_const_mul,integral_add (j.norm.const_mul A) ((i.norm.comp_sub_left ξ).const_mul B),
    integral_const_mul,integral_const_mul,integral_sub_left_eq_self (fun ξ => ‖U ξ‖) volume ξ,
    mul_right_comm ((2:ℝ)^(k+2)) (A*B₁+B*A₁)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left v p)
    (mul_le_mul_of_nonneg_left u q)) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(k+2)) (envelope_pos k N ξ).le)

end

/-! ## Products with a separate integral budget for each factor -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
variable {A B α β q : ℝ} {U V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}
open HeatFourier
variable {A₁ B₁ c : ℝ}

theorem represents_zero :
    Represents 0 k N α A f U ↔ Records k N α A f U := by
  constructor
  · intro u
    exact ⟨u.cont,fun ξ q => by simpa only [weight_zero] using u.bound ξ q,u.exact_at⟩
  intro u
  exact ⟨u.cont,fun ξ q => by rw [weight_zero]; exact u.bound ξ q,u.exact_at⟩

def MassAtMost (A : ℝ) (U : ℝ → ℝ → ℂ) := ∀ q, (∫ ξ, ‖U ξ q‖) ≤ A

theorem multiply (h : Records k N α A f U) (d : Records k N β B g V)
    (u : MassAtMost A₁ U) (v : MassAtMost B₁ V)
    (n : 2≤N) (l : 2≤k) :
    Records k N (α+β) (2^(k+2) * (A*B₁ + B*A₁)) (fun t q => f t q * g t q) (product U V) := by
  have w := represents_zero.mp
    ((represents_zero.mpr h).mul (represents_zero.mpr d) n l (Nat.zero_le _))
  have e : 1≤k := by omega
  refine ⟨w.cont,fun ξ q => ?_,w.exact_at⟩
  exact improved h.nonneg d.nonneg (fun η => h.bound η q) (fun η => d.bound η q)
    (h.integrable n e q) (d.integrable n e q) (u q) (v q) ξ

theorem scalar (h : Records k N α A f U) (c : ℝ) :
    Records k N α (A*|c|) (fun t q => f t q*c) (fun ξ q => U ξ q*(c:ℂ)) :=
  h.times (g:=fun _ => c) continuous_const fun _ => le_rfl

theorem apply_damp (h : Records k N α A f U) :
    Records k N 0 A (fun t q => damp α t * f t q) U := by
  refine ⟨h.cont,h.bound,fun t q => ?_⟩
  simp only [h.exact_at,damp,neg_zero,zero_mul,exp_zero,one_mul]

end

end TimeAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeAlgebra.improved
#print axioms MigrationGeometry.Carrier.TimeAlgebra.multiply
#print axioms MigrationGeometry.Carrier.TimeAlgebra.apply_damp
