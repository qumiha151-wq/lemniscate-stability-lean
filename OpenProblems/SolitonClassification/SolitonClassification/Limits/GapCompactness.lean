import SolitonClassification.Limits.ScaledRemainder
import SolitonClassification.Limits.CompactFamily

/-! # Compactness of the normalized differences before applying any corrector -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

namespace Pair
variable {r c : ℕ → ℝ} {f g : ℕ → ℝ → State} {z : State}
    (a : Pair r c f g z)
include a

theorem gap_d (n : ℕ) (x : ℝ) :
    HasDerivAt (gap c f g n) (amplified inputField r c f g n x) x :=
  (((a.first n).derivative x).sub ((a.second n).derivative x)).const_smul (c n)

theorem compact :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : ℝ → State,
      ∀ t, Tendsto (fun p => gap c f g (φ p.1) p.2) (focus t) (𝓝 (D t)) := by
  obtain ⟨C,i,m⟩ := a.bounded (L:=inputField) fun t =>
    input_smooth (q:=(data 0 t,z)) a.pos (speed_live a.pos t)
  obtain ⟨φ,k,b⟩ := extraction_of_frequently_atTop m.frequently
  have j : 0<max 1 C := i.trans_le (le_max_right ..)
  obtain ⟨ψ,u,D,v⟩ := compact_family (f:=fun n => gap c f g (φ n)) j
    (fun _ _ => (a.bound _ _).trans (le_max_left ..)) (by
      intro n s t
      rw [dist_eq_norm,dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f':=fun x => amplified inputField r c f g (φ n) x)
        (fun x _ => (a.gap_d (φ n) x).hasDerivWithinAt)
        (fun x _ => (b n x).trans (le_max_right ..)) (mem_univ _) (mem_univ _))
  exact ⟨φ ∘ ψ,k.comp u,D,v⟩

end Pair

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Pair.compact
