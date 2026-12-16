import SolitonClassification.MomentProof

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι α : Type*} {R : ℚ} {S : Set (Poly ι)}

theorem coordinates_cont (p : Poly ι) : Continuous (fun x => value x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [value_C];exact continuous_const
  | add p q a b => simp only [map_add];exact a.add b
  | mul_X p i a => simp only [value_mul,value_X];exact a.mul (continuous_apply i)

theorem feasible_compact (R : ℚ) (S : Set (Poly ι)) :
    IsCompact {x | Feasible R S x} := by
  have e : {x | Feasible R S x} =
      ((univ : Set ι).pi fun _ => Icc (-(R:ℝ)) (R:ℝ)) ∩
        ⋂ p∈S, {x | 0≤value x p} := by
    ext x
    simp only [mem_ofPred_eq,Feasible,mem_inter_iff,Set.mem_pi,mem_univ,forall_true_left,
      mem_Icc,abs_le,mem_iInter]
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (coordinates_cont _))

def view (p : α → Poly ι) (x : ι → ℝ) : α → ℝ := fun i => value x (p i)
def observed (R : ℚ) (S : Set (Poly ι)) (p : α → Poly ι) :=
  view p '' {x | Feasible R S x}

theorem observed_compact (R : ℚ) (S : Set (Poly ι)) (p : α → Poly ι) :
    IsCompact (observed R S p) :=
  (feasible_compact R S).image (continuous_pi fun _ => coordinates_cont _)

variable [Fintype α]

def energy (a c : α → ℝ) := ∑ i, (a i-c i)^2

theorem energy_zero {a c : α → ℝ} : energy a c ≤ 0 ↔ a=c := by
  constructor
  · intro h
    have d := h.antisymm (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have g := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i-c i))).mp d
    exact funext fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (g i (Finset.mem_univ _)))
  · rintro rfl
    simp [energy]

def center (q : α → ℚ) := fun i => (q i : ℝ)

/-- A point lies in a compact set if every rational centre sees
some member at least as close as the point. -/
theorem nearby {K : Set (α → ℝ)} (k : IsCompact K) (a : α → ℝ)
    (h : ∀ q, ∃ b∈K, energy b (center q) ≤ energy a (center q)) : a∈K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp k
  let E := {v : (α → ℝ) × K | energy v.2.val v.1 ≤ energy a v.1}
  have g : IsClosed E := isClosed_le
    (show Continuous (fun v : (α → ℝ) × K => energy v.2.val v.1) by
      unfold energy
      apply continuous_finsetSum
      intro i _
      exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_apply i).comp continuous_fst)).pow 2)
    (by unfold energy;fun_prop)
  have d : DenseRange (center (α:=α)) :=
    DenseRange.piMap (f:=fun _ : α => (fun x : ℚ => (x:ℝ))) (fun _ => Rat.denseRange_cast)
  have v : a ∈ Prod.fst '' E := by
    apply d.induction_on (p:=fun z => z∈Prod.fst '' E) a (isClosedMap_fst_of_compactSpace _ g)
    intro q
    obtain ⟨b,hb,w⟩ := h q
    exact ⟨(center q,⟨b,hb⟩),w,rfl⟩
  obtain ⟨⟨z,b⟩,u,rfl⟩ := v
  change energy b.val z ≤ energy z z at u
  rw [show energy z z=0 by simp [energy]] at u
  exact (energy_zero.mp u) ▸ b.property

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.feasible_compact
#print axioms ClosedSimilarity.ShapeMoments.observed_compact
#print axioms ClosedSimilarity.ShapeMoments.nearby
