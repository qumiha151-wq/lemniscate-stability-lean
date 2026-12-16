import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rescaled macroscopic equation in a fixed space coordinate.
    M is the time-independent density of the original parameter.
    The entries G, V and B are spatial, temporal and mixed derivatives. -/
structure Sheet (I : Set ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  a : ℝ
  M : ℝ → ℝ
  X : ℝ → ℝ → E
  G : ℝ → ℝ → E
  V : ℝ → ℝ → E
  B : ℝ → ℝ → E
  D : ℝ → ℝ → ℝ
  mass : ∀ x, 0 < M x
  regular : ∀ t ∈ I, ∀ x, G t x ≠ 0
  rate : ∀ t x, D t x = M x / ‖G t x‖ ^ 2
  dx : ∀ t ∈ I, ∀ x, HasDerivAt (X t) (G t x) x
  dt : ∀ t ∈ I, ∀ x, HasDerivAt (fun r => X r x) (V t x) t
  dxt : ∀ t ∈ I, ∀ x, HasDerivAt (V t) (B t x) x
  dtx : ∀ t ∈ I, ∀ x, HasDerivAt (fun r => G r x) (B t x) t
  equation : ∀ t ∈ I, ∀ x, HasDerivAt (fun z => D t z • G t z)
    ((-(D t x)⁻¹) • (V t x + a • X t x)) x

variable {I : Set ℝ} (p : Sheet I E) {t : ℝ} (ht : t ∈ I) (x : ℝ)
namespace Sheet

def W (t x : ℝ) := p.D t x • p.G t x
def R (t x : ℝ) := (p.a * ‖p.X t x‖ ^ 2 + ‖p.W t x‖ ^ 2) / 2
def flux (t x : ℝ) := -⟪p.V t x,p.W t x⟫
def loss (t x : ℝ) := ‖p.V t x‖ ^ 2
def source (t x : ℝ) := p.a * ⟪p.X t x,p.V t x⟫ - (p.D t x)^2 * ⟪p.G t x,p.B t x⟫

include ht

theorem positive : 0 < p.D t x := by
  rw [p.rate]
  exact div_pos (p.mass x) (pow_pos (norm_pos_iff.mpr (p.regular t ht x)) 2)

theorem volume : ‖p.W t x‖ ^ 2 = p.M x * p.D t x := by
  unfold W
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have h := ne_of_gt (norm_pos_iff.mpr (p.regular t ht x))
  rw [p.rate]
  field_simp

theorem space : HasDerivAt (p.R t) (p.flux t x / p.D t x) x := by
  have a := ((p.dx t ht x).norm_sq.const_mul p.a |>.add (p.equation t ht x).norm_sq).div_const 2
  change HasDerivAt _ ((p.a * (2*⟪p.X t x,p.G t x⟫) +
    2*⟪p.W t x, (-(p.D t x)⁻¹) • (p.V t x + p.a • p.X t x)⟫)/2) x at a
  have hd := (p.positive ht x).ne'
  unfold flux
  convert a using 1
  · rfl
  unfold W
  simp only [real_inner_smul_right,real_inner_smul_left,inner_add_right,
    real_inner_comm (p.G t x) (p.V t x),real_inner_comm (p.G t x) (p.X t x)]
  field_simp
  ring

theorem time : HasDerivAt (fun r => p.R r x) (p.source t x) t := by
  have h := ne_of_gt (norm_pos_iff.mpr (p.regular t ht x))
  have a : HasDerivAt _ _ t := ((p.dt t ht x).norm_sq.const_mul p.a |>.add (((hasDerivAt_const t (p.M x)).div
    (p.dtx t ht x).norm_sq (pow_ne_zero 2 h)).const_mul (p.M x))).div_const 2
  have aux (r : ℝ) : ‖p.W r x‖ ^ 2 = p.M x * (p.M x / ‖p.G r x‖ ^ 2) := by
    unfold W
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,p.rate]
    by_cases e : ‖p.G r x‖ = 0
    · simp [e]
    field_simp
  unfold R source
  simp only [aux,p.rate]
  convert a using 1 <;> try rfl
  field_simp
  ring

theorem flux_law : HasDerivAt (p.flux t) ((p.source t x + p.loss t x) / p.D t x) x := by
  have a : HasDerivAt _ _ x := (HasDerivAt.inner ℝ (p.dxt t ht x) (p.equation t ht x)).neg
  have hd := (p.positive ht x).ne'
  unfold source loss
  rw [← real_inner_self_eq_norm_sq]
  convert a using 1 <;> try rfl
  simp only [real_inner_smul_right,inner_add_right,real_inner_comm (p.X t x) (p.V t x),
    real_inner_comm (p.G t x) (p.B t x)]
  field_simp
  ring

theorem dissipation : HasDerivAt (fun r => p.R r x)
    (p.D t x * deriv (fun z => p.D t z * deriv (p.R t) z) x - ‖p.V t x‖^2) t := by
  have e : (fun z => p.D t z * deriv (p.R t) z) = p.flux t := by
    ext z
    rw [(p.space ht z).deriv]
    exact mul_div_cancel₀ _ (p.positive ht z).ne'
  rw [e,(p.flux_law ht x).deriv,mul_div_cancel₀ _ (p.positive ht x).ne']
  simpa only [loss,add_sub_cancel_right] using p.time ht x

end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.dissipation
