import Migration.FlowRecovery

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

variable (s : Regular p)
include s

theorem vector :
    P c p.physical t (l.a t q) = (l.m t q)⁻¹ • c.A t • p.R t q := by
  have e := (space c l t q (p.material t q s)).deriv
  rw [p.pulled,(p.dx t q).deriv] at e
  rw [e,smul_inv_smul₀ (c.pos t).ne',inv_smul_smul₀ (l.pos t q).ne']

theorem immersion : P c p.physical t (l.a t q) ≠ 0 := by
  have h : p.R t q ≠ 0 := by
    intro e
    have r := p.speed t q
    rw [← p.norm,e,norm_zero] at r
    norm_num at r
  rw [p.vector t q s]
  exact smul_ne_zero (inv_ne_zero (l.pos t q).ne') (smul_ne_zero (c.pos t).ne' h)

theorem flux_recovery : Chart.F c p.physical t (l.a t q) = (c.A t)⁻¹ • p.F t q := by
  have a := c.pos t
  have m := l.pos t q
  have h : 0 < ‖p.R t q‖^2 := (p.norm t q).symm ▸ p.speed t q
  have g : ‖p.R t q‖ ≠ 0 := by intro u; rw [u] at h; norm_num at h
  rw [Chart.F,p.vector t q s,F,p.value,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr m),abs_of_pos a]
  simp only [smul_smul]
  congr 1
  field_simp

theorem stress (cov : Function.Surjective (l.a t)) :
    DifferentiableAt ℝ (Chart.F c p.physical t) (l.a t q) := by
  let h := fun x => (inverse c l (c.t t,x)).2
  have hi (z : ℝ) : h (l.a t z) = z := congrArg Prod.snd (back c l (t,z))
  have eq : Chart.F c p.physical t = fun x => (c.A t)⁻¹ • p.F t (h x) := by
    funext x
    obtain ⟨z,rfl⟩ := cov x
    rw [hi,p.flux_recovery t z s]
  have f : DifferentiableAt ℝ h (l.a t q) := by
    have u : DifferentiableAt ℝ (fun y => (inverse c l y).2)
        ((fun x => (c.t t,x)) (l.a t q)) := (unframe c l s.toSmooth t q).snd
    have v : DifferentiableAt ℝ (fun x => (c.t t,x)) (l.a t q) :=
      by fun_prop
    exact u.comp (l.a t q) v
  have g : Differentiable ℝ (p.F t) := fun x => (p.df t x).differentiableAt
  rw [eq]
  exact (g.differentiableAt.comp _ f).const_smul ((c.A t)⁻¹)

theorem slice (cov : Function.Surjective (l.a t)) :
    Slice c l p.physical t (motion p.physical (c.t t)) (deriv (Chart.F c p.physical t)) :=
  ⟨fun x => p.material t x s,fun x => p.immersion t x s,
    fun x => (p.stress t x s cov).hasDerivAt⟩

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.vector
#print axioms MigrationGeometry.Chart.Graph.immersion
#print axioms MigrationGeometry.Chart.Graph.slice
