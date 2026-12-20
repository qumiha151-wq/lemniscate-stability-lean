import SolitonClassification.Sheets.MovingPhase

/-! # Joint convergence for arbitrary moving phase offsets on the real line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Series

variable {s : Series} {a d : ℕ → ℝ} {θ : ℝ} {z : Frame}
    (v : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 z)) (i : 0<z.1.2)
include v h i

theorem response_at (t : ℝ) : ∃ V : Frame, Tendsto
    (fun x => s.H x.1 • (s.seen a d x.1 x.2-s.atFrame a d x.1)) (focus t) (𝓝 V) := by
  let R := |t|+1
  have u : 0<R := by unfold R;positivity
  have b : 0<2*R := by positivity
  let f (w : ℝ) := (w+R)/(2*R)
  have e : f t ∈ Ioo (0:ℝ) 1 := by
    have y : -R<t := by unfold R;linarith [neg_abs_le t]
    have w : t<R := by unfold R;linarith [le_abs_self t]
    unfold f
    rw [mem_Ioo,lt_div_iff₀ b,div_lt_iff₀ b]
    constructor <;> linarith
  have u₁ : Tendsto (@Prod.fst ℕ ℝ) (focus t) atTop := tendsto_fst
  have u₂ : Tendsto (@Prod.snd ℕ ℝ) (focus t) (𝓝 t) := tendsto_snd
  have u₃ := ((show Continuous f by unfold f;fun_prop).tendsto t).comp u₂
  have k := s.launch_change v (-R)
  have y := short_stays v h i (-R)
  obtain ⟨U,p⟩ := local_response (r:=2*R) k y i u₁ u₃
    (u₃.eventually (Icc_mem_nhds e.1 e.2))
  obtain ⟨V,q⟩ := local_response (r:=2*R) k y i u₁
    (tendsto_const_nhds (x:=(1/2:ℝ))) (Eventually.of_forall fun _ => by norm_num)
  refine ⟨_,(p.sub q).congr ?_⟩
  intro x
  dsimp only [Function.comp_apply]
  rw [←smul_sub,sub_sub_sub_cancel_right,seen_shift,seen_shift,
    show 2*R*f x.2+-R=x.2 by unfold f;rw [mul_div_cancel₀ _ b.ne'];ring,
    show 2*R*(1/2)+-R=0 by ring,seen_zero]

theorem seen_limit (t : ℝ) :
    Tendsto (fun x => s.seen a d x.1 x.2) (focus t) (𝓝 z) := by
  obtain ⟨_,p⟩ := response_at v h i t
  have a₁ : Tendsto (fun x => s.H x.1) (focus t) atTop := s.high.comp tendsto_fst
  have k := (a₁.inv_tendsto_atTop.smul p).add (h.comp tendsto_fst)
  rw [zero_smul,zero_add] at k
  exact k.congr fun x => by
    rw [Pi.inv_apply,inv_smul_smul₀ (show s.H x.1≠0 from (s.p _).Hp.ne'),Function.comp_apply,sub_add_cancel]

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.response_at
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.seen_limit
