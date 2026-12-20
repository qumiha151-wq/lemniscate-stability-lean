import LengthGrowth.Inflections.UnitZeros

/-! # The nonlinear quarter flow eventually has one interior inflection and a simple endpoint zero -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open Edge Matching Quarter Corrector

variable {a : Profile} {R D η K M N J ρ F T : ℝ} {g : Forcing}
variable (S : ReadFamily a R D η K M N J ρ F T)

theorem value_zero (h : readBall a R D η K M N J ρ g) (ha : Front a)
    {t : ℝ} (ht : 0 ≤ t) : S.unitJet g t 0 0 = 0 := by
  have d := S.domain.bounds S.init.modes
  have i := (S.init.P.path_ends S.init.modes d.long d.forward g ht).1
  have l := S.quarter_one h t
  have r := core_one l (x:=0) (by linarith)
  rw [ReadFamily.unitJet,passJet_zero,mul_zero,mul_zero]
  change truncated a (actualQuarter a R (S.offset g) t) 0 + S.init.P.path g 0 t 0 = 0
  rw [truncated,r,ha.origin.1,i]
  ring

theorem evolving (ha : Front a) (c : Clear a) :
    ∃ (C R B η : ℝ) (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (Q : ℝ → ℝ → ℝ),
      Winding.Evolution a C R B η l W Q ∧
        ∀ᶠ t in atTop, Single (W t 0) (W t 1) 1 := by
  have hw : 0 < a.w := by linarith [ha.freq.1]
  obtain ⟨C,hC⟩ := Winding.round_end ha
  obtain ⟨D,η,K,M,N,J,ρ,F,T,hη,he,hh⟩ := solved_at ha
  obtain ⟨R,hR,U,g,hg⟩ := hh.exists
  let B := C + U.amount g
  let l := actualQuarter a R (U.offset g)
  have v : Winding.Evolution a C R B η l (U.unitJet g) (U.unitDot g) := by
    refine ⟨ha,hC,hw,hη,U.unit_flow ha hg,?_⟩
    intro t ht z hz
    rw [ReadFamily.unitJet,passJet_zero]
    exact Winding.read_gap hC hw (by linarith only [he,hw]) hR U hg.2.2.1 ht hz
  refine ⟨C,R,B,η,l,U.unitJet g,U.unitDot g,v,?_⟩
  have b : Tendsto (fun t => B * Real.exp (-η*t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hη))).const_mul B
  filter_upwards [eventually_ge_atTop (0:ℝ),slope_small U hg.2.2.1 hw,
    b.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100))] with t ht d e
  exact fixed_zeros c d.1 (U.unitSlope g t) (value_zero U hg.2.2.1 ha ht)
    (fun z i => (v.bound t ht z i).trans e.le) d.2

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.value_zero
#print axioms LengthGrowth.Inflections.evolving
