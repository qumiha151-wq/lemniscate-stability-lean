import LengthGrowth.TwoEnds.EstimateAddition

/-! # Constrained right inverses with the actual Frechet derivative at the initial shape -/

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

def Takes (a : Profile) (n : ℤ) (l m : ℝ) (Y : PairFields) (h : Targets) : Prop :=
  ∀ u v, Follows Y.1 u → Follows Y.2 v →
    fderiv ℝ (constraints a n m l) 0 (u 0 0,v 0 0) = h

theorem path_unique {Y : Fields} {u v : ℝ → LowJet} (h : Follows Y u) (k : Follows Y v)
    {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  refine trace_unique h.1 k.1 ?_ ht
  filter_upwards [h.2,k.2] with s r e
  exact funext fun i => (r i).trans (e i).symm

theorem takes_of_paths {Y : PairFields} {h : Targets} {u v : ℝ → LowJet}
    (hu : Follows Y.1 u) (hv : Follows Y.2 v)
    (e : fderiv ℝ (constraints a n m l) 0 (u 0 0,v 0 0) = h) :
    Takes a n l m Y h := by
  intro x y r s
  rw [path_unique r hu (le_refl 0),path_unique s hv (le_refl 0),e]

structure Constrained (a : Profile) (n : ℤ) (l m η C : ℝ) (P : Loads → PairFields → Prop) where
  S : JointInput →L[ℝ] PairFields
  regular : ∀ x, Paired l m a.w η (S x)
  law : ∀ g h, P g (S (g,h))
  target : ∀ g h, Takes a n l m (S (g,h)) h
  bound : ∀ g h, PairBound (S (g,h)) (C * (‖g‖ + ‖h‖ / sqrt l))

def UniformConstrained (a : Profile) (η : ℝ) (P : ℝ → ℝ → Loads → PairFields → Prop) : Prop :=
  ∃ L C : ℝ, 5 ≤ L ∧ 0 ≤ C ∧ ∀ l m, L ≤ l → L ≤ m → m ≤ 4*l → ∀ n : ℤ,
    Nonempty (Constrained a n l m η C (P l m))

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.path_unique
#print axioms LengthGrowth.TwoEnds.Closing.takes_of_paths
