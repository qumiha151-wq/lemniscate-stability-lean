import Migration.FlowPhysical

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

/-- The actual unscaled equation at a time in the range of the clock. -/
def Phase (s : ℝ) (Z : ℝ → ℝ → ℂ) : Prop :=
  ∀ x, deriv (Z s) x ≠ 0 ∧
    DifferentiableAt ℝ (fun r => Z r x) s ∧
    DifferentiableAt ℝ (Z s) x ∧
    DifferentiableAt ℝ (fun u => (‖deriv (Z s) u‖^2)⁻¹ • deriv (Z s) u) x ∧
    deriv (fun r => Z r x) s =
      -((‖deriv (Z s) x‖^2)⁻¹ • deriv (fun u => (‖deriv (Z s) u‖^2)⁻¹ • deriv (Z s) u) x)

theorem both (s : Regular p) (cov : Function.Surjective (l.a t)) :
    Phase (c.t t) p.physical ↔ ∀ x, p.Law t x := by
  have e (x : ℝ) := p.original t x (p.slice t s cov) (Eventually.of_forall p.pulled)
  constructor
  · exact fun h x => (e x).mp (h (l.a t x)).2.2.2.2
  · intro h y
    obtain ⟨x,rfl⟩ := cov y
    have d := p.material t x s
    have v := d.along (hasDerivAt_id' (c.t t)) (hasDerivAt_const (c.t t) (l.a t x)) rfl rfl
    exact ⟨p.immersion t x s,v.differentiableAt,d.spatial.differentiableAt,
      p.stress t x s cov,(e x).mpr (h x)⟩

theorem closure {T : ℝ} (h : 0 < T)
    (m : ∀ u, Function.Periodic (l.m u) T)
    (v : ∀ u, Function.Periodic (l.β u) T)
    (rep : Function.Periodic (p.X t) T) :
    Function.Periodic (p.physical (c.t t)) (l.length T) := by
  obtain ⟨cover,shift⟩ := (l.circle h m v).2 t
  intro x
  obtain ⟨z,rfl⟩ := cover.surjective x
  rw [← shift,p.realized,p.realized,rep z]

theorem closed_phase {I : Set ℝ} (s : Regular p) {T : ℝ} (h : 0 < T)
    (m : ∀ u, Function.Periodic (l.m u) T)
    (v : ∀ u, Function.Periodic (l.β u) T)
    (rep : ∀ t ∈ I, Function.Periodic (p.X t) T)
    (ode : ∀ t ∈ I, ∀ q, ∃ j, p.System t q j) :
    0 < l.length T ∧ ∃ Y : ℝ → ℝ → ℂ, ∀ r ∈ I,
      Function.Periodic (Y (c.t r)) (l.length T) ∧
      (∀ x, Y (c.t r) (l.a r x) = c.A r • p.X r x) ∧ Phase (c.t r) Y := by
  refine ⟨(l.circle h m v).1,p.physical,fun r hr => ⟨p.closure r h m v (rep r hr),
    p.realized r,(p.both r s ((l.circle h m v).2 r).1.surjective).mpr ?_⟩⟩
  intro x
  obtain ⟨j,e⟩ := ode r hr x
  exact (p.iff_system r x).mpr ⟨j,e,fun z ez => (p.unique r x ez).trans (p.unique r x e).symm⟩

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.both
#print axioms MigrationGeometry.Chart.Graph.closed_phase
