import Migration.Carrier.MovingFrame.VectorReadout

/-! # Smooth periodic matrices and the two partial derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

abbrev Mat := Bool → Bool → Factor

def act (M : Mat) (t x : ℝ) (v : Vec) : Vec :=
  fun i => (M i false).atTime t x * v false + (M i true).atTime t x * v true

def plus (M N : Mat) : Mat := fun i j =>
  ⟨fun z => (M i j).fn z + (N i j).fn z,⟨(M i j).reg.smooth.add (N i j).reg.smooth,
    fun t x => by rw [(M i j).reg.period,(N i j).reg.period]⟩⟩

def minus (M N : Mat) : Mat := fun i j =>
  ⟨fun z => (M i j).fn z - (N i j).fn z,⟨(M i j).reg.smooth.sub (N i j).reg.smooth,
    fun t x => by rw [(M i j).reg.period,(N i j).reg.period]⟩⟩

def compose (M N : Mat) : Mat := fun i j =>
  ⟨fun z => (M i false).fn z * (N false j).fn z + (M i true).fn z * (N true j).fn z,
   ⟨((M i false).reg.smooth.mul (N false j).reg.smooth).add
       ((M i true).reg.smooth.mul (N true j).reg.smooth),
    fun t x => by rw [(M i false).reg.period,(N false j).reg.period,
      (M i true).reg.period,(N true j).reg.period]⟩⟩

def dx (M : Mat) : Mat := fun i j => (M i j).dx

def dtFn (F : Factor) (z : ℝ × ℝ) := fderiv ℝ F.fn z (1,0)

theorem dt_deriv (F : Factor) (t x : ℝ) :
    HasDerivAt (fun s => F.atTime s x) (dtFn F (t,x)) t :=
  ((F.reg.smooth.differentiable (by decide)) (t,x)).hasFDerivAt.comp_hasDerivAt t
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) t x).hasDerivAt

def dt (M : Mat) : Mat := fun i j =>
  ⟨dtFn (M i j),⟨((M i j).reg.smooth.fderiv_right (by decide)).clm_apply contDiff_const,
    fun t x => (dt_deriv _ t (x+2*π)).unique
      ((dt_deriv _ t x).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (M i j).reg.period u x))⟩⟩

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.dt_deriv
