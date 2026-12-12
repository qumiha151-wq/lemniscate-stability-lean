import LengthGrowth.ActualFlow.PassSource
import LengthGrowth.ActualFlow.PassScale

/-! The moving cutoff and reference speed cancel in fixed coordinates.
Only the actual tangential velocity remains. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {L b : ℝ} {U : Fin 5 → ℝ → ℝ} {q : ℝ → ℝ}

def unitOperator (a : Profile) (L b : ℝ) (u : ℝ → ℝ) (z : ℝ) :=
  let k := restore a L b u
  let s := (L+b)*z
  B k s - driftEnd a L b u * z * deriv k s

theorem ReadSlice.cancel (h : ReadSlice L U)
    (ha : Matching.Front a) (hL : 2 ≤ L) (hb : |b| ≤ 1/2)
    (hp : ∀ᵐ x ∂endMeasure L,
      q x - referenceOp a L (U 0) x = scaleSource a L b (U 0) x) :
    ∀ᵐ z ∂endMeasure 1,
      let s := (L+b)*z
      let g := driftEnd a L b (U 0)
      q (L*z) + a.w*z*U 1 (L*z) +
        -g*(rate (L+b) 1 (4*s)*(a.k s-1) + z*deriv (truncated a (L+b)) s) =
        unitOperator a L b (U 0) z := by
  have hL' : 1 ≤ L := by linarith
  have hm := stretch_pos hL' hb
  have hl : 1 ≤ L+b := by linarith [(abs_le.mp hb).1]
  have ht := contDiff_infty.mp (truncated_smooth a (L+b)) 4
  have hi : ∀ᵐ x ∂endMeasure L, x ∈ Ioo 0 L := by
    rw [endMeasure, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [pass_scale_ae hL' hp,pass_scale_ae hL' (h.source_ae ha hl hm),
    pass_scale_ae hL' h.d₃,pass_scale_ae hL' hi] with z hd he hu hz
  have eq : stretch L b*(L*z) = (L+b)*z := by rw [← mul_assoc,stretch_mul hL']
  have dp := h.physical_jet hz hu hm ht 1
  change iteratedDeriv 1 _ _ = iteratedDeriv 1 _ _ + _ ^ (1:ℕ) * U 1 (L*z) at dp
  rw [iteratedDeriv_one,iteratedDeriv_one,pow_one,eq,← restore_eq] at dp
  dsimp only at he
  rw [eq,endRate_form hL' hb,mul_div_cancel_left₀ _ (zero_lt_one.trans_le hL').ne',
    (h.d₀ _).deriv] at he
  dsimp only [unitOperator]
  rw [dp,sub_eq_iff_eq_add'.mp hd,he]
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.cancel
