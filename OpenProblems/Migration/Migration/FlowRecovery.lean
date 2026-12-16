import Migration.FlowClockMap
import Migration.FlowEvolution

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

structure Regular (p : Graph c l) : Prop extends Smooth l where
  pos : Continuous (Function.uncurry p.z)
  vel : Continuous (Function.uncurry p.V)

def push (x : ℝ × ℝ) := c.A x.1 • p.X x.1 x.2
def physical (s x : ℝ) := p.push (inverse c l (s,x))

theorem realized : p.physical (c.t t) (l.a t q) = c.A t • p.X t q := by
  change p.push (inverse c l (change c l (t,q))) = _
  rw [back]
  rfl

theorem pulled : pull c l p.physical t = p.X t := by
  funext x
  rw [pull,p.realized,inv_smul_smul₀ (c.pos t).ne']

theorem atTime (s : Regular p) :
    DifferentiableAt ℝ (Function.uncurry p.physical) (c.t t,l.a t q) := by
  have ht : Continuous (Function.uncurry p.Y) := by
    have e : Function.uncurry p.Y = fun z => (p.V z.1 z.2) • Complex.I := by
      funext z
      apply Complex.ext <;> simp only [Function.uncurry,Y,Complex.smul_re,
        Complex.smul_im,Complex.I_re,Complex.I_im,smul_eq_mul,mul_one,mul_zero]
    rw [e]; exact s.vel.smul continuous_const
  have hg : Continuous (Function.uncurry p.R) := by
    have e : Function.uncurry p.R = fun z => (-Real.sin z.2) • (1:ℂ) + (p.z z.1 z.2) • Complex.I := by
      funext z
      apply Complex.ext <;> simp only [Function.uncurry,R,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
        smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
    rw [e]
    exact ((Real.continuous_sin.comp continuous_snd).neg.smul continuous_const).add (s.pos.smul continuous_const)
  have d := (joint p.time p.dx ht hg (t,q)).hasFDerivAt.differentiableAt
  have a : Differentiable ℝ c.A := fun z => (c.size z).differentiableAt
  have g : DifferentiableAt ℝ p.push (t,q) := (a.comp differentiable_fst).differentiableAt.smul d
  have k : DifferentiableAt ℝ p.push (inverse c l (change c l (t,q))) := by rw [back]; exact g
  exact k.comp _ (unframe c l s.toSmooth t q)

theorem material (s : Regular p) :
    Total p.physical (c.t t) (l.a t q) (motion p.physical (c.t t) (l.a t q))
      (P c p.physical t (l.a t q)) := total_of_diff (p.atTime t q s)

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.realized
#print axioms MigrationGeometry.Chart.Graph.material
