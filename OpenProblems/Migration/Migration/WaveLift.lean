import Migration.WaveEntropy

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lifted system. D is a positive auxiliary field. It is not
    defined by division by the speed. The scalar equation is an
    independent heat equation with prescribed loss. -/
structure Lift (I : Set ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  a : ℝ
  M : ℝ → ℝ
  X : ℝ → ℝ → E
  G : ℝ → ℝ → E
  V : ℝ → ℝ → E
  B : ℝ → ℝ → E
  D : ℝ → ℝ → ℝ
  mass : ∀ x, 0 < M x
  Y : ℝ → ℝ → ℝ
  L : ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ
  positive : ∀ t ∈ I, ∀ x, 0 < D t x
  value : ∀ t x, Y t x = (a * ‖X t x‖ ^ 2 + M x * D t x) / 2
  time : ∀ t ∈ I, ∀ x, HasDerivAt (fun r => Y r x) (L t x) t
  space : ∀ t ∈ I, ∀ x, HasDerivAt (Y t) (J t x / D t x) x
  heat : ∀ t ∈ I, ∀ x, HasDerivAt (J t) ((L t x + ‖V t x‖ ^ 2) / D t x) x
  dx : ∀ t ∈ I, ∀ x, HasDerivAt (X t) (G t x) x
  dt : ∀ t ∈ I, ∀ x, HasDerivAt (fun r => X r x) (V t x) t
  dxt : ∀ t ∈ I, ∀ x, HasDerivAt (V t) (B t x) x
  dtx : ∀ t ∈ I, ∀ x, HasDerivAt (fun r => G r x) (B t x) t
  equation : ∀ t ∈ I, ∀ x, HasDerivAt (fun z => D t z • G t z)
    ((-(D t x)⁻¹) • (V t x + a • X t x)) x

variable {I : Set ℝ} (p : Lift I E) {t : ℝ} (ht : t ∈ I) (x : ℝ)
namespace Lift

def W (t x : ℝ) := p.D t x • p.G t x
def R (t x : ℝ) := (p.a * ‖p.X t x‖ ^ 2 + ‖p.W t x‖ ^ 2) / 2
def flux (t x : ℝ) := -⟪p.V t x,p.W t x⟫
def loss (t x : ℝ) := ‖p.V t x‖ ^ 2
def source (t x : ℝ) := p.a * ⟪p.X t x,p.V t x⟫ - (p.D t x)^2 * ⟪p.G t x,p.B t x⟫

def defect (t x : ℝ) := p.R t x - p.Y t x
def current (t x : ℝ) := p.flux t x - p.J t x
def rate (t x : ℝ) := 2 * (p.L t x - p.a * ⟪p.X t x,p.V t x⟫) / p.M x
def potential (t x : ℝ) := 2 * p.rate t x / p.D t x
def slope (t x : ℝ) := (p.source t x - p.L t x) / p.D t x
include ht

theorem horizontal : HasDerivAt (p.R t) (p.flux t x / p.D t x) x := by
  have a := ((p.dx t ht x).norm_sq.const_mul p.a |>.add (p.equation t ht x).norm_sq).div_const 2
  change HasDerivAt _ ((p.a * (2*⟪p.X t x,p.G t x⟫) +
    2*⟪p.W t x, (-(p.D t x)⁻¹) • (p.V t x + p.a • p.X t x)⟫)/2) x at a
  have hd := (p.positive t ht x).ne'
  unfold flux
  convert a using 1
  · rfl
  unfold W
  simp only [real_inner_smul_right,real_inner_smul_left,inner_add_right,
    real_inner_comm (p.G t x) (p.V t x),real_inner_comm (p.G t x) (p.X t x)]
  field_simp
  ring

theorem flux_law : HasDerivAt (p.flux t) ((p.source t x + p.loss t x) / p.D t x) x := by
  have a : HasDerivAt _ _ x := (HasDerivAt.inner ℝ (p.dxt t ht x) (p.equation t ht x)).neg
  have hd := (p.positive t ht x).ne'
  unfold source loss
  rw [← real_inner_self_eq_norm_sq]
  convert a using 1 <;> try rfl
  simp only [real_inner_smul_right,inner_add_right,real_inner_comm (p.X t x) (p.V t x),
    real_inner_comm (p.G t x) (p.B t x)]
  field_simp
  ring


theorem gradient : HasDerivAt (p.defect t) (p.current t x / p.D t x) x := by
  unfold current
  rw [sub_div]
  exact (p.horizontal ht x).sub (p.space t ht x)

theorem divergence : HasDerivAt (p.current t) (p.slope t x) x := by
  have h := (p.flux_law ht x).sub (p.heat t ht x)
  rw [← sub_div,loss,add_sub_add_right_eq_sub] at h
  exact h

theorem density : HasDerivAt (fun r => p.D r x) (p.rate t x) t := by
  have m := (p.mass x).ne'
  have h := (((p.time t ht x).const_mul 2).sub
    ((p.dt t ht x).norm_sq.const_mul p.a)).div_const (p.M x)
  have e : (fun r => p.D r x) =
      fun r => (2 * p.Y r x - p.a * ‖p.X r x‖^2) / p.M x := by
    ext r
    rw [p.value]
    field_simp
    ring
  rw [e]
  unfold rate
  convert h using 1 <;> try rfl
  ring

omit ht in
theorem twice : 2 * p.defect t x =
    (p.D t x)^2 * ‖p.G t x‖^2 - p.M x * p.D t x := by
  unfold defect R W
  rw [p.value,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem reverse_heat : HasDerivAt (fun r => p.defect r x)
    (p.potential t x * p.defect t x - p.D t x * p.slope t x) t := by
  have hd := (p.positive t ht x).ne'
  have hm := (p.mass x).ne'
  have e : (fun r => p.defect r x) =
      fun r => ((p.D r x)^2 * ‖p.G r x‖^2 - p.M x * p.D r x) / 2 := by
    ext r
    rw [← p.twice]
    ring
  have h := ((((p.density ht x).pow 2).mul (p.dtx t ht x).norm_sq).sub
    ((p.density ht x).const_mul (p.M x))).div_const 2
  rw [e]
  unfold potential slope source
  rw [div_mul_eq_mul_div,mul_right_comm (2 : ℝ) (p.rate t x),p.twice]
  convert h using 1 <;> try rfl
  unfold rate
  norm_num
  field_simp
  ring

end Lift

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Lift.reverse_heat
