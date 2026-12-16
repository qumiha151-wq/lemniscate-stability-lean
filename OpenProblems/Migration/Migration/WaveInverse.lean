import Migration.WaveQuadrature
import Migration.WaveConditions
import Migration.WaveFamily

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
variable {p : Base} {v : ℝ → ℂ}

theorem realization (sm : ContDiff ℝ ∞ v) (p : Base) (t a b : ℝ) :
    ∃ f : Response p, f.U = solve p v t a b ∧ f.V = v := by
  obtain ⟨f,h⟩ := p.respond (smooth_solution p t a b sm)
  have a1 : f.P = forward p v t := by
    ext z
    unfold Response.P
    rw [h,solve,p.vector_scal]
  have a2 : f.B = bend p v a b := by
    ext z
    unfold Response.B Response.F
    rw [h,solve,p.vector_area,mul_div_cancel_left₀ _ (p.positive z).ne']
  refine ⟨f,h,?_⟩
  ext1 z
  apply projections (p.positive z)
  · rw [(f.closed_system z).1,a1,
        show deriv (forward p v t) = q p v from funext fun x => (df p t sm x).deriv,
        (dq p sm z).deriv]
    rfl
  · rw [(f.closed_system z).2,a1,a2]
    exact (solve_rate p t a b sm z).symm

theorem reconstruction (f : Response p) (period : Function.Periodic f.U T)
    (sm : ContDiff ℝ ∞ f.V) :
    f.U = solve p f.V (f.P 0) (f.C 0) (f.S 0) := by
  obtain ⟨hq,dc,ds⟩ := f.variation_of_constants period sm
  have hc : f.C = anchored (f.C 0) (j p f.V) :=
    funext (integrate (smooth_j p sm).continuous dc)
  have hs : f.S = anchored (f.S 0) (k p f.V) :=
    funext (integrate (smooth_k p sm).continuous ds)
  have hp : f.P = forward p f.V (f.P 0) :=
    funext (integrate (smooth_q p sm).continuous (fun z => by rw [← hq]; exact f.dP z))
  have hb (z : ℝ) : f.B z = bend p f.V (f.C 0) (f.S 0) z := by
    unfold bend
    rw [← hc,← hs]
    unfold Response.C Response.S
    linear_combination -f.B z * p.unit z
  ext1 z
  apply projections (p.positive z)
  · rw [solve,p.vector_scal,← hp]
    rfl
  · rw [solve,p.vector_area,← hb]
    exact (mul_div_cancel₀ _ (p.positive z).ne').symm

theorem split (p : Base) (v : ℝ → ℂ) (t a b : ℝ) :
    solve p v t a b = p.neutral t a b + solve p v 0 0 0 := by
  ext1 z
  simp only [solve,Base.neutral,Base.vector,Pi.add_apply,bend,forward,anchored,div_eq_mul_inv]
  module

theorem unique_parameters {t a b t' a' b' : ℝ} :
    solve p v t a b = solve p v t' a' b' → t = t' ∧ a = a' ∧ b = b' := by
  rw [split,split p v t' a' b']
  exact fun e => p.neutral_injective (add_right_cancel e)

/-- A complete solution by integration, with all the free constants exhibited. -/
theorem all (p : Base) (sm : ContDiff ℝ ∞ v) (per : Function.Periodic v T) (u : ℝ → ℂ) :
    (Function.Periodic u T ∧ ∃ f : Response p, f.U = u ∧ f.V = v) ↔
      compatible p v ∧ ∃ t a b : ℝ, u = solve p v t a b := by
  constructor
  · rintro ⟨period,f,rfl,rfl⟩
    exact ⟨f.required period sm,f.P 0,f.C 0,f.S 0,reconstruction f period sm⟩
  · rintro ⟨c,t,a,b,rfl⟩
    exact ⟨periodic_solution p t a b sm per c,realization sm p t a b⟩

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.realization
#print axioms MigrationGeometry.Wave.Plane.Inverse.all
#print axioms MigrationGeometry.Wave.Plane.Inverse.unique_parameters
