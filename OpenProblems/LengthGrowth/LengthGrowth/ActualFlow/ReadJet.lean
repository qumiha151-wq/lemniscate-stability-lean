import LengthGrowth.ActualFlow.ReadFourth

/-! The five real spatial components and the time component agree with
the complex weighted equation on the moving interval. All finite-index
identities hold simultaneously outside one exceptional set. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge Corrector

set_option maxHeartbeats 850000

private theorem load_is_real {F : Forcing} (h : realLoad F = F) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, F t x = ((F t x).re : ℂ) := by
  have he := realLoad_ae F
  rw [h] at he
  filter_upwards [he] with t ht
  have ho := realH_ae (F t)
  change F t = realH (F t) at ht
  rw [← ht] at ho
  exact ho

private theorem undo_weight {a : ℂ} {η t r q : ℝ} (ha : a = (a.re : ℂ))
    (hr : r = Real.exp (-η*t) * a.re + q) :
    a + ((Real.exp (η*t) * q : ℝ) : ℂ) = ((Real.exp (η*t) * r : ℝ) : ℂ) := by
  rw [hr, mul_add, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel,
    Real.exp_zero, one_mul, Complex.ofReal_add, ← ha]

namespace Response

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
  (P : Response a R η C K ρ k w v)

def pathJet (g : Forcing) (t : ℝ) (i : Fin 5) (x : ℝ) : ℝ :=
  ![P.path g 0 t x, P.path g 1 t x, P.upper g 0 t x, P.upper g 1 t x, P.fourth g t x] i

theorem pathJet_meas (m : Modes R M N a.w η w v) (g : Forcing) (i : Fin 5) :
    Measurable (Function.uncurry (fun t x => P.pathJet g t i x)) := by
  fin_cases i
  · exact (P.path_cont m g 0).measurable
  · exact (P.path_cont m g 1).measurable
  · exact P.upper_meas m g 0
  · exact P.upper_meas m g 1
  · exact P.fourth_meas m g

theorem pathJet_ae (g : Forcing) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R a.w t), ∀ i : Fin 5,
      P.pathJet g t i x = Real.exp (-η*t) * ((P.Y g).1 i t x).re +
        modeJet R a.w C w v (P.z g) i.val t x := by
  have h := P.regular g
  filter_upwards [h.1.spatial.read h.2.2, h.2.2] with t ht hu
  have sub : endMeasure (lengthAt R a.w t) ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have h₀ : P.U g t 0 = (P.Y g).1 0 t := hu 0
  have h₁ : P.U g t 1 = (P.Y g).1 1 t := hu 1
  have h₂ : P.U g t 2 = (P.Y g).1 2 t := hu 2
  filter_upwards [ht.1.value, ht.1.slope, ht.2.1, ht.2.2, ae_mono sub (P.fourth_ae g t)]
    with x p q r s d
  rw [h₀] at p
  rw [h₁] at q
  rw [h₂] at r
  let F (i : ℕ) (y : ℝ) := Real.exp (-η*t) * y + modeJet R a.w C w v (P.z g) i t x
  intro i
  fin_cases i
  · exact congrArg (F 0) p
  · exact congrArg (F 1) q
  · exact congrArg (F 2) r
  · exact congrArg (F 3) s
  · exact d

theorem shift_ae (g : Forcing) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R a.w t),
      (∀ i, shiftSpace a R η C w v (P.Y g) (P.z g) t i x =
        ((Real.exp (η*t) * P.pathJet g t i x : ℝ) : ℂ)) ∧
      shiftTime a R η C w v (P.Y g) (P.z g) t x =
        ((Real.exp (η*t) * P.dot g t x : ℝ) : ℂ) := by
  have h := (P.regular g).1
  filter_upwards [P.pathJet_ae g, ae_all_iff.mpr (fun i => load_is_real (h.realSpace i)),
    load_is_real h.realTime] with t hj hs ht
  have sub : endMeasure (lengthAt R a.w t) ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  filter_upwards [hj, ae_mono sub (ae_all_iff.mpr hs), ae_mono sub ht, ae_mono sub (P.dot_ae g t)]
    with x hp h₁ h₂ hd
  exact ⟨fun i => undo_weight (h₁ i) (hp i), undo_weight h₂ hd⟩

#print axioms pathJet_meas
#print axioms pathJet_ae
#print axioms shift_ae

end Response
end LengthGrowth.RotatingFront.Rows.Join
