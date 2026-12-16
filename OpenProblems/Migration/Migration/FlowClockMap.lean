import Migration.FlowPartial
import Migration.FlowWrap

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable (c : Clock) (l : Label)

def change (x : ℝ × ℝ) := (c.t x.1,l.a x.1 x.2)
def inverse := Function.invFun (change c l)

theorem injective : Function.Injective (change c l) := by
  have u : StrictMono c.t := strictMono_of_deriv_pos fun r => by
    rw [(c.time r).deriv]; exact pow_pos (c.pos r) _
  rintro ⟨t,q⟩ ⟨s,r⟩ a
  have e := Prod.mk.inj a
  have v := u.injective e.1
  change t = s at v
  subst s
  rw [show q = r from (l.increasing t).injective e.2]

theorem back (x : ℝ × ℝ) : inverse c l (change c l x) = x :=
  Function.leftInverse_invFun (injective c l) x

def triangle (a b h : ℝ) (pa : 0 < a) (pb : 0 < b) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun x := (a*x.1,h*x.1+b*x.2)
  invFun y := (y.1/a,(y.2 - h*(y.1/a))/b)
  left_inv := by
    intro x
    apply Prod.ext <;> dsimp <;> field_simp
    ring
  right_inv := by
    intro y
    apply Prod.ext <;> dsimp <;> field_simp
    ring
  map_add' := by
    intro x y
    apply Prod.ext <;> simp <;> ring
  map_smul' := by
    intro r x
    apply Prod.ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

structure Smooth (l : Label) : Prop where
  m : Continuous (Function.uncurry l.m)
  v : Continuous (fun x : ℝ × ℝ => l.m x.1 x.2 * l.β x.1 x.2)

theorem frame (s : Smooth l) (t q : ℝ) :
    HasStrictFDerivAt (change c l)
      (triangle (c.A t^4) (l.m t q) (l.m t q*l.β t q)
        (pow_pos (c.pos t) 4) (l.pos t q) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t,q) := by
  have d := joint (Y := fun r z => (c.t r,l.a r z))
    (V := fun r z => (c.A r^4,l.m r z*l.β r z)) (G := fun r z => (0,l.m r z))
    (fun r z => (c.time r).prodMk (l.time r z))
    (fun r z => (hasDerivAt_const z (c.t r)).prodMk (l.space r z))
    (show Continuous (fun z : ℝ × ℝ => (c.A z.1^4,l.m z.1 z.2*l.β z.1 z.2)) from
      (((continuous_iff_continuousAt.mpr (fun r => (c.size r).continuousAt)).comp
        continuous_fst).pow 4).prodMk s.v) (continuous_const.prodMk s.m) (t,q)
  convert d using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro z
  rw [linear_apply]
  apply Prod.ext <;> simp [triangle] <;> ring

theorem unframe (s : Smooth l) (t q : ℝ) :
    DifferentiableAt ℝ (inverse c l) (change c l (t,q)) :=
  ((frame c l s t q).to_local_left_inverse (g := inverse c l)
    (Eventually.of_forall (back c l))).hasFDerivAt.differentiableAt

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.back
#print axioms MigrationGeometry.Chart.frame
#print axioms MigrationGeometry.Chart.unframe
