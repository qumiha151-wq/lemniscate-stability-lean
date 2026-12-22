import Migration.Carrier.MovingFrame.TimeDerivative

/-! # Pointwise two-component readout and addition of continuous inputs -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable (l : a ≤ b) {f g : ContinuousData a b}

abbrev Vec := Bool → ℂ

def vector (l : a ≤ b) (p r : ℕ) (f : ContinuousData a b) (t x : ℝ) : Vec :=
  fun e => val l p r f e t x

theorem base_add (f g : ContinuousData a b) (e : Bool) (t x : ℝ) :
    val l p 0 (f+g) e t x = val l p 0 f e t x + val l p 0 g e t x := by
  apply (val_base l p (f+g) e t x).unique
  apply ((val_base l p f e t x).add (val_base l p g e t x)).congr_fun
  intro n
  simp only [coord,liftPath,map_add,ContinuousMap.add_apply,add_mul]

theorem vector_add (p : ℕ) (f g : ContinuousData a b) (t x : ℝ) :
    vector l p 0 (f+g) t x = vector l p 0 f t x + vector l p 0 g t x :=
  funext fun e => base_add l f g e t x

theorem vector_x (f : ContinuousData a b) (h : r+1 ≤ p) (t x : ℝ) (i : Bool) :
    HasDerivAt (fun y => vector l p r f t y i) (vector l p (r+1) f t x i) x :=
  val_x l p r f i t h x

theorem vector_cf (f : ContinuousData a b) (e : Bool) (u : Icc a b) (n : ℤ) :
    cf 0 (fun x => vector l 0 0 f u x e) n = get (e,n) f u := by
  rw [show (fun x => vector l 0 0 f u x e) = val l 0 0 f e u by rfl,
    val_cf l 0 0 f e le_rfl,pow_zero,one_mul,raw_zero]

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.vector_x
#print axioms MigrationGeometry.Carrier.MovingFrame.vector_cf
