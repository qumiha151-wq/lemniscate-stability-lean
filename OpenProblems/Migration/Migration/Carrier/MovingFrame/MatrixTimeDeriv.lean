import Migration.Carrier.MovingFrame.MatrixSpaceDeriv

/-! # Time product rule for continuous evolution in a moving frame -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

variable (l : a ≤ b) {f g : ContinuousData a b}

theorem Term.time (u : Term p p 0 M (supTimes a b) L) (m : Motion p f g)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) (i : Bool) :
    HasDerivAt (fun s => vector l p 0 (L f) s x i)
      ((act (dt M) t x (vector l p 0 f t x) + act M t x (vector l 0 0 g t x)) i) t := by
  apply (act_t M t x (vector l 0 0 g t x) (u:=fun s => vector l p 0 f s x)
    (fun j => m.derivative l j t ht x) i).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact congrFun (u.physical l f (Nat.zero_le p) (Ioo_subset_Icc_self hs) x) i

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Term.time
