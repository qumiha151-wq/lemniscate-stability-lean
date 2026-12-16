import Migration.WaveTerminal
import Migration.WaveLift
import Migration.WaveBarrier

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar field is the only auxiliary unknown up to its derivatives.
    Every solution of the original equation has a canonical lift. -/
def Sheet.lift {I : Set ℝ} (p : Sheet I E) : Lift I E where
  a := p.a
  M := p.M
  X := p.X
  G := p.G
  V := p.V
  B := p.B
  D := p.D
  mass := p.mass
  dx := p.dx
  dt := p.dt
  dxt := p.dxt
  dtx := p.dtx
  equation := p.equation
  Y := p.R
  L := p.source
  J := p.flux
  positive := fun _ h => p.positive h
  value := by
    intro r x
    unfold Sheet.R Sheet.W
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,p.rate]
    by_cases e : ‖p.G r x‖ = 0
    · simp [e]
    field_simp
  time := fun _ h => p.time h
  space := fun _ h => p.space h
  heat := fun _ h => p.flux_law h

theorem Sheet.lift_exact {I : Set ℝ} (p : Sheet I E) (t x : ℝ) :
    p.lift.defect t x = 0 := sub_self _

namespace Lift
variable {a b P k : ℝ} (p : Lift (Icc a b) E)

/-- Only a lower bound on twice the logarithmic time derivative
    of the scalar rate is needed in the comparison argument. -/
structure Cylinder (P k : ℝ) : Prop where
  order : a ≤ b
  period : 0 < P
  joint : ContinuousOn (Function.uncurry p.defect) (Icc a b ×ˢ Icc 0 P)
  cycles : ∀ r ∈ Icc a b, Function.Periodic (p.defect r) P
  lower : ∀ r ∈ Icc a b, ∀ x, 0 < k + p.potential r x

variable {p} (c : p.Cylinder P k)
include c
theorem stability {C : ℝ} (hc : 0 ≤ C) (h : ∀ x, |p.defect b x| ≤ C)
    {s : ℝ} (hs : s ∈ Icc a b) (x : ℝ) :
    Real.exp (k*s) * |p.defect s x| ≤ Real.exp (k*b) * C := by
  have t := terminal c.order c.period c.joint c.cycles
    (fun _ e => p.reverse_heat e) p.positive (fun _ e => p.gradient e)
    (fun _ e => p.divergence e) c.lower hc
  rcases le_total 0 (p.defect s x) with l|l
  · rw [abs_of_nonneg l]
    simpa using t 1 (by simpa using fun z => (abs_le.mp (h z)).2) s hs x
  · rw [abs_of_nonpos l]
    simpa using t (-1) (by
      intro z
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (h z)) s hs x

theorem compatible (fit : ∀ x, p.D b x * ‖p.G b x‖^2 = p.M x)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    p.D t x * ‖p.G t x‖^2 = p.M x := by
  have e (y : ℝ) : |p.defect b y| ≤ 0 := by
    have h := p.twice (t := b) y
    rw [sq,mul_assoc,fit,mul_comm (p.D b y),sub_self] at h
    have : p.defect b y = 0 := by linarith
    simp [this]
  have z := stability c le_rfl e ht x
  rw [mul_zero] at z
  have u : p.defect t x = 0 := by
    by_contra ne
    exact (mul_pos (Real.exp_pos _) (abs_pos.mpr ne)).not_ge z
  apply mul_left_cancel₀ (p.positive t ht x).ne'
  have v := p.twice (t := t) x
  rw [u,mul_zero,sq,mul_assoc,mul_comm (p.M x)] at v
  exact sub_eq_zero.mp v.symm

theorem immersed (fit : ∀ x, p.D b x * ‖p.G b x‖^2 = p.M x)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) : p.G t x ≠ 0 := by
  intro h
  have u := compatible c fit ht x
  rw [h,norm_zero] at u
  exact (p.mass x).ne (by simpa using u)

theorem rate_eq (fit : ∀ x, p.D b x * ‖p.G b x‖^2 = p.M x)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) : p.D t x = p.M x / ‖p.G t x‖^2 :=
  (eq_div_iff (pow_ne_zero 2 (norm_pos_iff.mpr (immersed c fit ht x)).ne')).mpr
    (compatible c fit ht x)

def recover (c : p.Cylinder P k)
    (fit : ∀ x, p.D b x * ‖p.G b x‖^2 = p.M x) : Sheet (Icc a b) E where
  a := p.a
  M := p.M
  X := p.X
  G := p.G
  V := p.V
  B := p.B
  D := fun t x => p.M x / ‖p.G t x‖^2
  mass := p.mass
  regular := fun _ e => immersed c fit e
  rate := fun _ _ => rfl
  dx := p.dx
  dt := p.dt
  dxt := p.dxt
  dtx := p.dtx
  equation := by
    intro t ht x
    simp_rw [← rate_eq c fit ht]
    exact p.equation t ht x

theorem unchanged (fit : ∀ x, p.D b x * ‖p.G b x‖^2 = p.M x) :
    (recover c fit).X = p.X ∧ (recover c fit).V = p.V ∧
    ∀ r ∈ Icc a b, (recover c fit).D r = p.D r :=
  ⟨rfl,rfl,fun _ h => funext fun z => (rate_eq c fit h z).symm⟩

end Lift

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.lift_exact
#print axioms MigrationGeometry.Wave.Lift.stability
#print axioms MigrationGeometry.Wave.Lift.recover
#print axioms MigrationGeometry.Wave.Lift.unchanged
