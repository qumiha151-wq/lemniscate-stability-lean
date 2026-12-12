import LengthGrowth.ActualFlow.GateBlock

/-! Uniform estimates for the forcing and two observation parameters.
The source correction decays like the inverse three-halves power of the
length. The norm of the observation grows at most like its square root. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

abbrev Input := Forcing × Targets

def Scaled (T : Input →L[ℝ] Input) (l A B : ℝ) : Prop :=
  ∀ (g : Forcing) (h : Targets),
    ‖(T (g,h)).1‖ ≤ 2*‖g‖ + 2*(A/(l*Real.sqrt l))*‖h‖ ∧
    ‖(T (g,h)).2‖ ≤ 2*‖h‖ + 2*(B*Real.sqrt l)*‖g‖

theorem scaled_block {l A B : ℝ} (hl : 1 ≤ l) (hs : 2*A*B ≤ l)
    (P : Forcing →L[ℝ] Targets) (F : Targets →L[ℝ] Forcing)
    (hP : ‖P‖ ≤ B * Real.sqrt l) (hF : ‖F‖ ≤ A / (l * Real.sqrt l)) :
    ∃ T : Input →L[ℝ] Input, Scaled T l A B ∧ ∀ g h,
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

theorem Scaled.uniform {T : Input →L[ℝ] Input} {l A B : ℝ} (ht : Scaled T l A B)
    (hl : 1 ≤ l) (hA : 0 ≤ A) (g : Forcing) (h : Targets) :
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

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.scaled_block
#print axioms LengthGrowth.RotatingFront.Rows.Join.Scaled.uniform
