import LengthGrowth.ActualFlow.ReadEnergyBase

/-! The two correction modes as bounded maps into space-time L².
All five spatial components have the same column bounds. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

set_option maxHeartbeats 850000

variable {a : Profile} {R ω η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

private theorem lift_size {q : Forcing} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hq : ‖q‖^2 ≤ 8*M^2/R) : ‖q‖ ≤ 4*M/Real.sqrt R := by
  have hp := zero_lt_one.trans_le hR
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt hp.le, mul_pow]
  exact hq.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hp.le)

theorem ReadBounds.jet_columns (h : ReadBounds R M N ω η w v) (C : ℝ) (i : Fin 5) :
    ∃ T : Targets →L[ℝ] Forcing, ‖T‖ ≤ 4 * readFactor M N C / Real.sqrt R ∧
      ∀ z : Targets, Reads (T z) (fun t x =>
        ((Real.exp (η*t) * modeJet R ω C w v z i.val t x : ℝ) : ℂ)) := by
  have hi : i.val ≤ 4 := by omega
  obtain ⟨F,hF,hr⟩ := cost_lift h.long h.forward
    (fast_space_cont R ω h.modes.mass.smooth i.val hi)
    (fun t ht x hx => h.modes.fast.endpoints t ht x (.inr hx) i.val)
    (h.modes.fast.spatial i.val hi)
  obtain ⟨G,hG,hs⟩ := cost_lift h.long h.forward
    (space_cont R ω h.modes.normalized.smooth i.val hi)
    (fun t ht x hx => h.modes.slow.endpoints t ht x (.inr hx) i.val)
    (h.modes.slow.spatial i.val hi)
  refine ⟨columns C F G, ?_, fun z => columns_reads hr hs C z⟩
  refine (columns_norm C F G).trans ((add_le_add
    (lift_size h.long h.mass hF) (mul_le_mul_of_nonneg_left
      (lift_size h.long h.circle hG) (by positivity : 0 ≤ 1+|C|))).trans ?_)
  calc
    _ = 4 * (M + (1+|C|)*N) / Real.sqrt R := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (by norm_num)) (Real.sqrt_nonneg R)

theorem Response.pathJet_rep (P : Response a R η C K ρ k w v)
    (h : ReadBounds R M N a.w η w v) (i : Fin 5) :
    ∃ T : Targets →L[ℝ] Forcing, ‖T‖ ≤ 4 * readFactor M N C / Real.sqrt R ∧
      ∀ g : Forcing, WeightedRead R a.w η (fun t => P.pathJet g t i)
        ((P.Y g).1 i + T (P.z g)) := by
  obtain ⟨T,hT,he⟩ := h.jet_columns C i
  refine ⟨T,hT,fun g => WeightedRead.of_mode (he (P.z g)) ?_⟩
  filter_upwards [P.shift_ae g] with t ht
  filter_upwards [ht] with x hx
  exact hx.1 i

theorem Response.pathJet_mem (P : Response a R η C K ρ k w v)
    (h : ReadBounds R M N a.w η w v) (g : Forcing) (i : Fin 5) :
    ∀ᵐ t ∂half, MemLp (P.pathJet g t i) 2 (endMeasure (lengthAt R a.w t)) := by
  obtain ⟨_,_,he⟩ := P.pathJet_rep h i
  exact (he g).mem

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadBounds.jet_columns
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.pathJet_rep
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.pathJet_mem
