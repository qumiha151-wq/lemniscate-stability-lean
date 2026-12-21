import LengthGrowth.TwoEnds.PrimitiveRow

/-! # Factorizing primitive and contact terms through the same decaying weight -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem half_mem : MemLp (fun s : ℝ => damp (s/2)) 2 half := by
  unfold damp
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  have eq (s : ℝ) : Real.exp (-(1/256)*(s/2)) ^ 2 = Real.exp (-(1/256)*s) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [eq]
  exact integrableOn_exp_mul_Ioi (by norm_num) 0

theorem damp_half (s : ℝ) : damp s * boost (s/2) = damp (s/2) := by
  rw [damp,boost,← Real.exp_add,damp]
  congr 1
  ring

theorem weight_map (F : ℝ → X →L[ℂ] ℂ) (c : Continuous F) {B : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → ‖F s‖ ≤ B * boost (s/2)) :
    ∃ T : X →L[ℂ] H, ∀ v, ⇑(T v) =ᵐ[half] fun s => (damp s : ℂ) * F s v := by
  have k : Continuous (fun s => (damp s : ℂ) • F s) := by
    unfold damp
    fun_prop
  have m : MemLp (fun s => (damp s : ℂ) • F s) 2 half := by
    apply (half_mem.const_mul B).mono' k.aestronglyMeasurable
    filter_upwards [half_pos] with s hs
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (damp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h s hs.le) (damp_pos _).le).trans_eq ?_
    rw [mul_left_comm,damp_half]
  refine ⟨lift (m.toLp _),fun v => ?_⟩
  filter_upwards [lift_apply (m.toLp _) v,m.coeFn_toLp] with s hs e
  rw [hs,e]
  rfl

theorem weight_primitive :
    ∃ T : H →L[ℂ] H, ∀ v, ⇑(T v) =ᵐ[half] fun s => (damp s : ℂ) * prim v s := by
  have b (x : ℝ) (hx : 0 ≤ x) : ‖primRow x‖ ≤ 512 * boost (x/2) := by
    refine (primRow_norm hx).trans ?_
    have p : Real.sqrt x ≤ 1+x := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    unfold boost
    linarith [Real.add_one_le_exp ((1/256)*(x/2))]
  obtain ⟨T,h⟩ := weight_map primRow primRow_cont b
  refine ⟨T,fun v => ?_⟩
  filter_upwards [half_pos,h v] with s p hs
  rw [hs,primRow_apply v p.le]

theorem weight_contact :
    ∃ T : LowJet →L[ℂ] H, ∀ v, ⇑(T v) =ᵐ[half] fun s => (damp s : ℂ) * tag v := by
  apply weight_map (fun _ => tag) continuous_const (B := ‖tag‖)
  intro s hs
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.weight_primitive
#print axioms LengthGrowth.TwoEnds.Cut.weight_contact
