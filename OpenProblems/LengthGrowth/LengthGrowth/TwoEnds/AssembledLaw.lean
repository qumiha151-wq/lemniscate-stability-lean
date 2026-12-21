import LengthGrowth.TwoEnds.ConstrainedInverse

/-! # A two-arm field satisfying the reference PDE and both actual initial conditions -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

variable {P Q : Loads → PairFields → Prop}

namespace System
variable (U : System K l m η C D M N n)
variable (J : Correction U.right U.pulse K U.source B)

def assemble : JointInput →L[ℝ] PairFields :=
  U.R.S.comp U.forced + (J.X.comp U.params).prod 0

theorem assembled (x : JointInput) : U.assemble J x =
    ((U.R.S (U.forced x)).1 + J.X (U.params x),(U.R.S (U.forced x)).2) := by
  simp [assemble,Prod.ext_iff]

theorem domain (x : JointInput) : Paired l m a.w η (U.assemble J x) := by
  rw [U.assembled]
  exact paired_add (U.R.regular _) (J.regular _) (J.center _)

theorem equation (g : Loads) (h : Targets) : ReferenceLaw K l m g (U.assemble J (g,h)) := by
  rw [U.assembled]
  obtain ⟨p,q⟩ := U.R.equation (U.forced (g,h))
  have k := reference_add p (J.law (U.params (g,h)))
  rw [U.right_load] at k
  rw [U.left_load] at q
  exact ⟨k,q⟩

theorem initial (hl : 1 ≤ l) (hm : 1 ≤ m) (g : Loads) (h : Targets) :
    Takes a n l m (U.assemble J (g,h)) h := by
  rw [U.assembled]
  let f := U.forced (g,h)
  let z := U.params (g,h)
  refine takes_of_paths (follows_add (U.T.right f) (J.path z)) (U.T.left f) ?_
  rw [(derivative U.right.diff U.left.diff n hm hl).fderiv]
  change U.right.diff.B ((U.T.U 0 f).1 0 + J.U z 0 0) +
    -(align n (U.left.diff.B ((U.T.U 0 f).2 0))) = h
  rw [map_add,J.target,add_right_comm]
  exact U.block.data g h

end System
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.System.domain
#print axioms LengthGrowth.TwoEnds.Closing.System.equation
#print axioms LengthGrowth.TwoEnds.Closing.System.initial
