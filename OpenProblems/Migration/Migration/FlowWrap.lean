import Migration.FlowCurrent
import Migration.WaveCircle

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Label
variable (p : Label) (t : ℝ)

theorem increasing : StrictMono (p.a t) :=
  strictMono_of_deriv_pos fun q => by
    rw [(p.space t q).deriv]
    exact p.pos t q

theorem covers {T : ℝ} (h : 0 < T) (per : Function.Periodic (p.m t) T) :
    Function.Bijective (p.a t) ∧
    ∀ x, p.a t (x+T) = p.a t x + (p.a t T - p.a t 0) := by
  let g := fun x => p.a t x - p.a t 0
  have v : StrictMono g := fun x y k => by unfold g; linarith only [p.increasing t k]
  have d (x : ℝ) : HasDerivAt g (p.m t x) x := (p.space t x).sub_const _
  obtain ⟨w,u⟩ := full_phase (θ := g) h (sub_self _) v d per
  refine ⟨⟨(p.increasing t).injective,?_⟩,?_⟩
  · intro y
    obtain ⟨z,m⟩ := u (y-p.a t 0)
    unfold g at m
    exact ⟨z,by linarith⟩
  · intro x
    have s := w x
    unfold g at s
    linarith

def length (T : ℝ) := p.a 0 T - p.a 0 0

theorem circle {T : ℝ} (h : 0 < T) (per : ∀ t, Function.Periodic (p.m t) T)
    (vel : ∀ t, Function.Periodic (p.β t) T) :
    0 < p.length T ∧ ∀ t,
      Function.Bijective (p.a t) ∧ ∀ x, p.a t (x+T) = p.a t x + p.length T := by
  have d (s : ℝ) : HasDerivAt (fun r => p.a r T - p.a r 0) 0 s := by
    have w := (p.time s T).sub (p.time s 0)
    have hp := per s 0
    have hv := vel s 0
    rw [zero_add] at hp hv
    rw [hp,hv,sub_self] at w
    exact w
  refine ⟨sub_pos.mpr ((p.increasing 0) h),?_⟩
  intro r
  have e : p.a r T - p.a r 0 = p.length T := Plane.fixed d r
  exact ⟨(p.covers r h (per r)).1,fun x => by rw [(p.covers r h (per r)).2 x,e]⟩

end Label

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Label.covers
#print axioms MigrationGeometry.Chart.Label.circle
