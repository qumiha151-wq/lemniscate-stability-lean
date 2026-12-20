import LengthGrowth.Inflections.ReturnSimple
import LengthGrowth.Inflections.RelabelRoots

/-! # Six simple zeros on every half-open period after folding and material relabeling -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

variable {A B : ℝ} {f g q : ℝ → ℝ}

theorem count_halves (v : (zeros f 0 2).ncard = 3)
    (g : (zeros f 2 2).ncard = 3) : (zeros f 0 4).ncard = 6 := by
  let z := zeros f 0 2
  have d : Disjoint z (zeros f 2 2) := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨_,i⟩,_⟩ ⟨⟨j,_⟩,_⟩
    linarith
  have m : zeros f 0 4 = z ∪ zeros f 2 2 := by
    ext x
    simp only [z,zeros,Set.mem_ofPred,Set.mem_Ico,Set.mem_union]
    constructor
    · rintro ⟨⟨i,j⟩,e⟩
      rcases lt_or_ge x 2 with r|r
      · exact Or.inl ⟨⟨i,by linarith⟩,e⟩
      exact Or.inr ⟨⟨r,by linarith⟩,e⟩
    rintro (⟨⟨i,j⟩,e⟩|⟨⟨i,j⟩,e⟩) <;> exact ⟨⟨by linarith,by linarith⟩,e⟩
  rw [m,Set.ncard_union_eq d (finite_of_ncard_pos (by unfold z; omega))
    (finite_of_ncard_pos (by omega)),g]
  exact congrArg (· + 3) v


theorem ArcRoots.six (h : ArcRoots f 0 2) : SixSimple (folded f) := by
  have p := folded_period f
  refine ⟨fun a => (zero_count (by norm_num) p a 0).trans ?_,periodic_regular p (fun _ => h.folded_regular)⟩
  exact count_halves h.count_pair.1 h.count_pair.2

theorem Three.material {Z : ℝ → ℝ} {c : ℝ} (h : Three f g A B)
    (d : ∀ s, HasDerivAt f (g s) s) (a : ArcMap q A B)
    (u : ∀ x, HasDerivAt Z (deriv Z x) x) (p : ∀ x, 0 < deriv Z x)
    (e : ∀ x, Z (x+4) = Z x+4) (i : c ≠ 0) :
    SixSimple (fun x => c*folded (f ∘ q) (Z x)) :=
  ((h.arc d).reparam a).six.change u p e i

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.count_halves
#print axioms LengthGrowth.Inflections.ArcRoots.six
#print axioms LengthGrowth.Inflections.Three.material
