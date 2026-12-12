import LengthGrowth.ActualFlow.EdgeCoercive
import LengthGrowth.ActualFlow.EdgeDomain
import LengthGrowth.ActualFlow.EdgeResponse

/-! Green identities for the two half-line boundary conventions. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Edge

def Green (V : Submodule ℂ Jet) : Prop :=
  ∀ i : Fin 3, ∃ K : V →L[ℂ] H, ‖K‖ ≤ 1 ∧ ∀ d e : V,
    inner ℂ (readJet V (Fin.castLE (by decide : 3 ≤ 5) i) d)
      (readJet V (Fin.castLE (by decide : 3 ≤ 5) i) e) =
      inner ℂ (readJet V 0 d) (K e)

theorem readJet_bound (V : Submodule ℂ Jet) (i : Fin 5) : ‖readJet V i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro d
  rw [one_mul]
  exact norm_le_pi_norm d.val i

private theorem neg_norm_one {B : Type} [NormedAddCommGroup B] (x : B) (h : ‖x‖ ≤ 1) :
    ‖-x‖ ≤ 1 := by rwa [norm_neg]

private theorem green_of_parts (V : Submodule ℂ Jet)
    (h₁ : ∀ d e : V, inner ℂ (d.val 1) (e.val 1) = -inner ℂ (d.val 0) (e.val 2))
    (h₂ : ∀ d e : V, inner ℂ (d.val 2) (e.val 2) = inner ℂ (d.val 0) (e.val 4)) :
    Green V := by
  intro i
  fin_cases i
  · exact ⟨readJet V 0, readJet_bound V 0, fun _ _ => rfl⟩
  · refine ⟨-readJet V 2, neg_norm_one (readJet V 2) (readJet_bound V 2), ?_⟩
    intro d e
    change inner ℂ (d.val 1) (e.val 1) = inner ℂ (d.val 0) (-e.val 2)
    rw [inner_neg_right, h₁]
  · exact ⟨readJet V 4, readJet_bound V 4, h₂⟩

theorem green_left : Green domain :=
  green_of_parts domain
    (fun d e => jet_parts d.property.1 e.property.1 0 1 (.inl d.property.2.1))
    (fun d e => energy_cross _ _ d.property.1 e.property.1 (.inl ⟨d.property.2, e.property.2⟩))

theorem green_right : Green evenDomain :=
  green_of_parts evenDomain
    (fun d e => jet_parts d.property.1 e.property.1 0 1 (.inr e.property.2.1))
    (fun d e => energy_cross _ _ d.property.1 e.property.1 (.inr ⟨d.property.2, e.property.2⟩))

theorem even_unique (d : E) (hd : d.val 0 = 0) : d = 0 := by
  have step (i : Fin 4) (h : d.val i.castSucc = 0) : d.val i.succ = 0 :=
    derivative_unique _ _ h (d.property.1 i)
  have h₁ : d.val 1 = 0 := step 0 hd
  have h₂ : d.val 2 = 0 := step 1 h₁
  have h₃ : d.val 3 = 0 := step 2 h₂
  have h₄ : d.val 4 = 0 := step 3 h₃
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hd
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

#print axioms green_left
#print axioms green_right
#print axioms readJet_bound
#print axioms even_unique

end LengthGrowth.RotatingFront.Rows.Edge
