import SolitonClassification.Transverse.SmallSections

/-! # The positive incoming orbit and its limiting transverse constant are unique -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open FrozenStress

namespace Germ
variable {z y : Orbit}

theorem translate (u : Incoming z) (v : Incoming y) :
    ∃ s t : ℝ, ∀ x, frozenPoint z (s+x) = frozenPoint y (t+x) := by
  obtain ⟨a,h,l⟩ := sections u
  obtain ⟨b,i,r⟩ := sections v
  have g := lt_min h i
  obtain ⟨s,k,m⟩ := l _ ⟨g,min_le_left _ _⟩
  obtain ⟨t,j,p⟩ := r _ ⟨g,min_le_right _ _⟩
  exact ⟨s,t,fun x => by rw [frozen_shift,frozen_shift,same_past k j (m.trans p.symm)]⟩

theorem unique (u : Incoming z) (v : Incoming y) {a b : ℝ}
    (k : Tendsto z.rawI atTop (𝓝 a)) (j : Tendsto y.rawI atTop (𝓝 b)) : a=b := by
  obtain ⟨s,t,d⟩ := translate u v
  have g (x) : z.rawI (s+x)=y.rawI (t+x) := by
    have q := congrArg (fun x => √(innerAmp x)*(innerArea x/innerAmp x)) (d x)
    exact q
  exact tendsto_nhds_unique
    ((k.comp (tendsto_atTop_add_const_left _ s tendsto_id)).congr g)
    (j.comp (tendsto_atTop_add_const_left _ t tendsto_id))

theorem canonical :
    ∃! C : ℝ, C ≤ -1/100 ∧ ∀ z : Orbit, Incoming z → Tendsto z.rawI atTop (𝓝 C) := by
  obtain ⟨a,d,_⟩ := unique_tip (show (0:ℝ) < 1/10^13 by positivity) le_rfl
  obtain ⟨C,i,h⟩ := d.negative
  refine ⟨C,⟨i,?_⟩,fun b v => tendsto_nhds_unique (v.2 _ d.incoming) h⟩
  intro z v
  obtain ⟨b,_,j,_⟩ := v.signed_limit
  rw [unique d.incoming v h j]
  exact j

end Germ

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Germ.translate
#print axioms ClosedSimilarity.Limits.Ray.Germ.canonical
