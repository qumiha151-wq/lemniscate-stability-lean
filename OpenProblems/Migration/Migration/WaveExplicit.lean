import Migration.WaveMoments

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
variable (p : Base) (v : ℝ → ℂ)

/-- In these coordinates only the three unweighted primitives and
    one further integration of the tangential primitive are needed. -/
def radial (a b x : ℝ) :=
  a * p.cosine x + b * p.sine x +
    (q p v x - p.cosine x * int (mx p v) x - p.sine x * int (my p v) x) / (2*p.δ)

def simple (t a b : ℝ) := p.vector (forward p v t) (radial p v a b)
def shiftX := p.cosine 0 * q p v 0 / (2*p.δ)
def shiftY := p.sine 0 * q p v 0 / (2*p.δ)

variable {v}
theorem radial_eq (sm : ContDiff ℝ ∞ v) (a b x : ℝ) :
    radial p v a b x = bend p v (a + shiftX p v) (b + shiftY p v) x := by
  have d := p.pos.ne'
  unfold radial bend anchored shiftX shiftY
  field_simp
  linear_combination p.cosine x * real_primitive p sm x +
    p.sine x * imag_primitive p sm x - q p v x * p.unit x

theorem simple_eq (sm : ContDiff ℝ ∞ v) (t a b : ℝ) :
    simple p v t a b = solve p v t (a + shiftX p v) (b + shiftY p v) := by
  unfold simple solve
  rw [funext (radial_eq p sm a b)]

theorem solution_unique (sm : ContDiff ℝ ∞ v) {t a b t' a' b' : ℝ}
    (e : simple p v t a b = simple p v t' a' b') : t = t' ∧ a = a' ∧ b = b' := by
  rw [simple_eq p sm,simple_eq p sm] at e
  obtain ⟨h,ha,hb⟩ := unique_parameters e
  exact ⟨h,add_right_cancel ha,add_right_cancel hb⟩

theorem first_moments (sm : ContDiff ℝ ∞ v) (per : Function.Periodic v T) (u : ℝ → ℂ) :
    (Function.Periodic u T ∧ ∃ f : Response p, f.U = u ∧ f.V = v) ↔
      moments p v ∧ ∃ t a b : ℝ, u = simple p v t a b := by
  rw [all p sm per,moment_criterion p sm]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,a,b,rfl⟩
    refine ⟨t,a-shiftX p v,b-shiftY p v,?_⟩
    rw [simple_eq p sm,sub_add_cancel,sub_add_cancel]
  · rintro ⟨t,a,b,rfl⟩
    exact ⟨t,_,_,simple_eq p sm t a b⟩

theorem iff_periodic (sm : ContDiff ℝ ∞ v) (per : Function.Periodic v T) :
    (∃ f : Response p, Function.Periodic f.U T ∧ f.V = v) ↔ moments p v := by
  constructor
  · rintro ⟨f,h,rfl⟩
    exact (moment_criterion p sm).mp (f.required h sm)
  · intro e
    obtain ⟨h,f,hf,hv⟩ := (first_moments p sm per (simple p v 0 0 0)).mpr
      ⟨e,0,0,0,rfl⟩
    rw [← hf] at h
    exact ⟨f,h,hv⟩

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.iff_periodic
#print axioms MigrationGeometry.Wave.Plane.Inverse.first_moments
#print axioms MigrationGeometry.Wave.Plane.Inverse.solution_unique
