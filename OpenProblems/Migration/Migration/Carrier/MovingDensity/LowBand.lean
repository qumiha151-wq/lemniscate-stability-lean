import Migration.Carrier.MovingDensity.ThicknessComparison
import Migration.Carrier.Correction.CorrectionRadius

/-! # Mass and flux comparison over the full low-frequency band after arbitrary logarithmic losses -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {B : ℝ}
open Correction
variable {α β C : ℝ} {p : ℕ}

theorem cost_power (a : 0<α) (h : 1≤N) :
    Peaks.cost (N^(-α)) ≤ (3+α)*loss 1 N := by
  have n : 0<N := zero_lt_one.trans_le h
  rw [Peaks.cost,log_div (by norm_num) (rpow_pos_of_pos n _).ne',log_rpow n,
    loss,pow_one]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),log_nonneg h]

theorem small_cost (a : 0<α) (b : β<α) (c : 0<C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ K : ℝ, 0≤K →
      C * loss p N * (4*N^(-α)*cost (N^(-α)) K) ≤ N^(-β)*K := by
  let W := C * 4 * (213820*Phase.heightC) * (3+α)
  have v : 0<Phase.heightC := by linarith [Phase.height_large]
  have w : 0<W := by unfold W; positivity
  filter_upwards [absorb_gap (neg_lt_neg b) (inv_pos.mpr w) (p+1),
    eventually_ge_atTop 1] with N r n
  intro K k
  have d : 0<N := zero_lt_one.trans_le n
  have g := loss_pos n p
  have y : W * (loss (p+1) N * N^(-α)) ≤ N^(-β) :=
    (le_inv_mul_iff₀ w).mp r
  have z := mul_le_mul_of_nonneg_left (cost_power a n)
    (show 0≤C*loss p N*4*N^(-α)*(213820*Phase.heightC) by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right y k)
  rw [show loss (p+1) N = loss p N * loss 1 N by rw [loss,loss,loss,pow_succ,pow_one]]
  unfold W cost
  linear_combination K*z

end

/-! ## Arbitrary power windows and the low-frequency jump at the actual exponents -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {B : ℝ}
open Correction
variable {α β C : ℝ} {p : ℕ}

structure Matched (u v : Phase) (μ K : ℝ) : Prop where
  left : u.Data μ K
  right : v.Data μ K
  continuous_left : Continuous u.r
  continuous_right : Continuous v.r
  frequency : v.om=u.om
  source : forcing v=forcing u
  mass : v.P=u.P

theorem Matched.compare (w : Matched u v μ K) (d : u.d≤B) (l : v.d≤B)
    (s : B≤1/200000000) (x : ℝ) :
    ‖density v x-density u x‖ ≤ 4*B*cost B K ∧
    ‖v.I x-u.I x‖ ≤ μ^2*(4*B*cost B K) :=
  uniform w.left w.right w.continuous_left w.continuous_right
    d l s w.frequency w.source w.mass x

theorem lower_band {γ : ℝ} (a : 0<α) (b : β<α) (c : 0<C) (p : ℕ) (l : 0≤γ) (r : 0≤B) :
    ∀ᶠ N : ℝ in atTop, ∀ {u v : Phase} {μ K : ℝ}, Matched u v μ K →
      u.d ≤ N^(-α) → v.d ≤ N^(-α) → |u.om.im| ≤ B*N^γ → ∀ x,
        C*loss p N * ‖density v x-density u x‖ ≤ N^(-β)*K ∧
        C*loss p N * ‖v.I x-u.I x‖ ≤ N^(γ-β)*K := by
  have h₀ := small_cost a b (by positivity : 0<C*(1+B)) p
  have t : Tendsto (fun N : ℝ => N^(-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop a
  filter_upwards [h₀,eventually_ge_atTop 1,
    t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/200000000))] with N h n s
  intro u v μ K w d d' i x
  obtain ⟨e,f⟩ := w.compare d d' s x
  have m : μ^2 ≤ (1+B)*N^γ := by
    rw [w.left.m,add_mul,one_mul]
    exact add_le_add (one_le_rpow n l) i
  have y := mul_pos c (loss_pos n p)
  have k := h K w.left.pn
  have z := (norm_nonneg _).trans e
  have j := f.trans (mul_le_mul_of_nonneg_right m z)
  constructor
  · refine (mul_le_mul_of_nonneg_left e y.le).trans (le_trans ?_ k)
    apply mul_le_mul_of_nonneg_right _ z
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right c.le (by linarith)) (loss_pos n _).le
  apply (mul_le_mul_of_nonneg_left j y.le).trans
  have e' := mul_le_mul_of_nonneg_left k (rpow_pos_of_pos (zero_lt_one.trans_le n) γ).le
  rw [sub_eq_add_neg,rpow_add (zero_lt_one.trans_le n)]
  linarith only [e']

/-- The customary cutoff is on |ξ|, not on 1+|ξ|. The factor multiplying
the cutoff can be arbitrarily large but fixed independently of N. -/
theorem on_band (c : 0<C) (p : ℕ) (b : 0≤B) :
    ∀ᶠ N : ℝ in atTop, ∀ {u v : Phase} {μ K : ℝ}, Matched u v μ K →
      u.d ≤ N^(-(77/100:ℝ)) → v.d ≤ N^(-(77/100:ℝ)) →
      |u.om.im| ≤ B*N^(74/100:ℝ) → ∀ x,
        C*loss p N * ‖density v x-density u x‖ ≤ N^(-(76/100:ℝ))*K ∧
        C*loss p N * ‖v.I x-u.I x‖ ≤ N^(-(2/100:ℝ))*K := by
  have e := lower_band (by norm_num : (0:ℝ)<77/100)
    (by norm_num : (76:ℝ)/100 < 77/100) c p (by norm_num : (0:ℝ)≤74/100) b
  rw [show (74:ℝ)/100-76/100= -(2/100:ℝ) by norm_num] at e
  exact e

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.small_cost
#print axioms MigrationGeometry.Carrier.MovingDensity.lower_band
#print axioms MigrationGeometry.Carrier.MovingDensity.on_band
