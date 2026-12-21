import LengthGrowth.TwoEnds.LinearTraces

/-! # Simultaneous correction of a Banach space load and two exact scalar readings -/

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

theorem block {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] Targets) (F : Targets →L[ℝ] X)
    (hs : ‖F‖ * ‖B‖ ≤ 1/2) :
    ∃ T : (X × Targets) →L[ℝ] (X × Targets), ∀ g h,
      (T (g,h)).1 + F (T (g,h)).2 = g ∧ B (T (g,h)).1 + (T (g,h)).2 = h ∧
      ‖(T (g,h)).1‖ ≤ 2*‖g‖ + 2*‖F‖*‖h‖ ∧
      ‖(T (g,h)).2‖ ≤ 2*‖h‖ + 2*‖B‖*‖g‖ := by
  have hn : ‖-(F.comp B)‖ ≤ 1/2 := by
    rw [norm_neg]
    exact (F.opNorm_comp_le B).trans hs
  obtain ⟨S,hS,hL⟩ := invert_half _ hn
  let H := ContinuousLinearMap.snd ℝ X Targets
  let P := S.comp (ContinuousLinearMap.fst ℝ X Targets - F.comp H)
  refine ⟨P.prod (H - B.comp P),fun g h => ?_⟩
  let f := S (g - F h)
  have he : f + -(F (B f)) = g - F h := hL _
  have hf : ‖f‖ ≤ 2 * ‖g‖ + 2*‖F‖*‖h‖ := by
    refine (S.le_of_opNorm_le hS _).trans ?_
    linarith only [norm_sub_le g (F h),F.le_opNorm h]
  change f + F (h - B f) = g ∧ B f + (h - B f) = h ∧ ‖f‖ ≤ _ ∧ ‖h - B f‖ ≤ _
  refine ⟨?_,by abel,hf,?_⟩
  · rw [map_sub,← sub_add_cancel g (F h)]
    rw [show g - F h = f + -(F (B f)) from he.symm]
    abel
  · refine (norm_sub_le h _).trans ((add_le_add le_rfl (B.le_opNorm f)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hf (norm_nonneg B),
      mul_le_mul_of_nonneg_right hs (norm_nonneg h)]

abbrev JointInput := Loads × Targets

def Controlled (T : JointInput →L[ℝ] JointInput) (l A B : ℝ) : Prop :=
  ∀ (g : Loads) (h : Targets),
    ‖(T (g,h)).1‖ ≤ 2*‖g‖ + 2*(A/(l*Real.sqrt l))*‖h‖ ∧
    ‖(T (g,h)).2‖ ≤ 2*‖h‖ + 2*(B*Real.sqrt l)*‖g‖

theorem controlled_block {l A B : ℝ} (hl : 1 ≤ l) (hs : 2*A*B ≤ l)
    (P : Loads →L[ℝ] Targets) (F : Targets →L[ℝ] Loads)
    (hP : ‖P‖ ≤ B * Real.sqrt l) (hF : ‖F‖ ≤ A / (l * Real.sqrt l)) :
    ∃ T : JointInput →L[ℝ] JointInput, Controlled T l A B ∧ ∀ g h,
      (T (g,h)).1 + F (T (g,h)).2 = g ∧ P (T (g,h)).1 + (T (g,h)).2 = h := by
  have hp : 0 < l := by linarith
  have hn : ‖F‖ * ‖P‖ ≤ 1/2 := by
    calc
      _ ≤ A / (l * Real.sqrt l) * (B * Real.sqrt l) :=
        mul_le_mul hF hP (norm_nonneg _) ((norm_nonneg _).trans hF)
      _ = A * B / l := by field_simp
      _ ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨T,hT⟩ := block P F hn
  refine ⟨T,fun g h => ?_,fun g h => ⟨(hT g h).1,(hT g h).2.1⟩⟩
  obtain ⟨_,_,h₁,h₂⟩ := hT g h
  exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

theorem Controlled.uniform {T : JointInput →L[ℝ] JointInput} {l A B : ℝ} (ht : Controlled T l A B)
    (hl : 1 ≤ l) (hA : 0 ≤ A) (g : Loads) (h : Targets) :
    ‖(T (g,h)).1‖ + ‖(T (g,h)).2‖ / Real.sqrt l ≤
      (2+2*B)*‖g‖ + (2+2*A)*(‖h‖ / Real.sqrt l) := by
  have hp : 0 < l := by linarith
  have h₁ : A/(l*Real.sqrt l) ≤ A / Real.sqrt l :=
    div_le_div_of_nonneg_left hA (by positivity)
      (le_mul_of_one_le_left (by positivity) hl)
  obtain ⟨hf,hz⟩ := ht g h
  calc
    _ ≤ 2*‖g‖ + 2*(A/Real.sqrt l)*‖h‖ +
        (2*‖h‖ + 2*(B*Real.sqrt l)*‖g‖) / Real.sqrt l :=
      add_le_add (hf.trans (by gcongr)) (div_le_div_of_nonneg_right hz (by positivity))
    _ = _ := by field_simp; ring

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.block
#print axioms LengthGrowth.TwoEnds.Closing.controlled_block
#print axioms LengthGrowth.TwoEnds.Closing.Controlled.uniform
