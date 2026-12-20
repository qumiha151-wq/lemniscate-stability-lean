import SolitonClassification.Reflection.RationalTargets

/-! # A common reduced rational rotation at both branches -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def RationalTurn (a : ℝ) (m n : ℕ) :=
  0<m ∧ 0<n ∧ Nat.Coprime m n ∧ a=2*π*m/n

theorem half_turn : RationalTurn π 1 2 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  push_cast;ring

theorem odd_turn {d : ℝ} (i : d<0) {a : ℝ} {u H : Data ℝ} {Z : Path State}
    (p : Realized a (rationalData i) u H Z) :
    ∀ᶠ j : ℕ in atTop, RationalTurn (rotation (slice Z j)) (turns d j) (copies d j) := by
  filter_upwards [p.angle_eq,(turns_large i).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with j h k n
  refine ⟨k,copies_pos _ _,coprime _ _,?_⟩
  rw [h]
  change π*(1+rationalLevel d j/(j:ℝ)^2)=_
  rw [rationalLevel,copies]
  push_cast
  field_simp
  ring

theorem two_rational {d : ℝ} (i : d∈Ioo bottom edge) :
    ∃ (h : d<0) (a b : ℝ) (u v H K : Data ℝ) (Z W : Path State), a≠b ∧
      Realized a (rationalData h) u H Z ∧ Realized b (rationalData h) v K W ∧
      ∀ᶠ j : ℕ in atTop, RationalTurn (rotation (slice Z j)) (turns d j) (copies d j) ∧
        rotation (slice Z j)=rotation (slice W j) ∧
        (slice Z j 1).2.1.1≠(slice W j 1).2.1.1 := by
  have h := i.2.trans window.2
  obtain ⟨a,b,u,v,H,K,Z,W,n,p,q,k⟩ := two_readings (T:=rationalData h) i
  refine ⟨h,a,b,u,v,H,K,Z,W,n,p,q,?_⟩
  filter_upwards [odd_turn h p,k] with j m o
  exact ⟨m,o.2⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.odd_turn
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.two_rational
