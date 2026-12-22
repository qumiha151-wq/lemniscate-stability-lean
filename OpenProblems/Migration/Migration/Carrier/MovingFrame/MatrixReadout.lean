import Migration.Carrier.MovingFrame.MatrixConvolution

/-! # Identify bounded convolution operators with the physical product -/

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

variable (l : a ≤ b) (f : ContinuousData a b) (t : Icc a b) (h : r ≤ q)

theorem Term.component (u : Term p q r M (supTimes a b) L) (h : r ≤ q) (e : Bool) :
    val l p 0 (L f) e t = fun x => act M t x (vector l q r f t x) e := by
  change val l p 0 (L f) e t =
    fun x => piece l q r M f t e false x + piece l q r M f t e true x
  have c := piece_cont l f t h M e
  have d := piece_cyc l f t h M e
  refine unique_cf (cyclic_zero.mpr (val_cycle l p 0 _ e t (Nat.zero_le _)))
    (val_cont l p 0 _ e t (Nat.zero_le _)) (cyclic_zero.mpr ((d false).add (d true)))
    ((c false).add (c true)) ?_
  intro n
  have z := (u.eval f t (e,n)).prod_fiberwise (piece_sum l f t h M e · n)
  rw [val_cf l p 0 (L f) e (Nat.zero_le _),pow_zero,one_mul,← z.tsum_eq,tsum_bool,
    cf_add 0 _ (c false) (c true)]

theorem Term.readout (u : Term p q r M (supTimes a b) L) (h : r ≤ q) (x : ℝ) :
    vector l p 0 (L f) t x = act M t x (vector l q r f t x) := by
  funext e
  exact congrFun (u.component l f t h e) x

theorem Term.physical (u : Term p q r M (supTimes a b) L) (h : r ≤ q)
    {s : ℝ} (hs : s ∈ Icc a b) (x : ℝ) :
    vector l p 0 (L f) s x = act M s x (vector l q r f s x) :=
  u.readout l f ⟨s,hs⟩ h x

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Term.component
#print axioms MigrationGeometry.Carrier.MovingFrame.Term.readout
#print axioms MigrationGeometry.Carrier.MovingFrame.Term.physical
