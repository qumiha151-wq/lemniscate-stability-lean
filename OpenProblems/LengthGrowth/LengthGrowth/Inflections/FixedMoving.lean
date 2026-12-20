import LengthGrowth.ActualFlow.GateMain

/-! # The moving inverse for an arbitrary specified rotating front -/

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

theorem moving_at {a : Profile} (h : Front a) (D : ℝ) (hD : 0 ≤ D) :
    ∃ η K M N : ℝ, 0 < η ∧ η < a.w/256 ∧ η < 1/8 ∧
      0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧
      ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ w v : ℝ → ℝ, Modes R M N a.w η w v ∧
        ∀ (c : ℝ → ℝ) (C : ℝ), Sensor R D C c → Joint a η R C K c w v := by
  have hw : 0 < a.w := by linarith [h.freq.1]
  have hmax : |a.w| ≤ 1/8 := by rw [abs_of_pos hw]; linarith [h.freq.2]
  obtain ⟨A,ha⟩ := front_realization h
  obtain ⟨η,hp,hu,hη,hl,_⟩ := front_inverse h ha hmax (show 0 < a.w/256 by positivity)
  obtain ⟨c⟩ := (center_solver hl (real_linearization h ha)).chart green_left
  obtain ⟨r⟩ := (flat_solver (η:=η) (by linarith)).chart green_right
  obtain ⟨R₀,H,hR,hH,hS⟩ := reference_inverse h hw.le ha c r
  obtain ⟨M,N,hM,hN,hm⟩ := two_controls
  let B := (1+D)*H
  have v := price_nonneg hD hM hN
  have b : 0 ≤ B := by unfold B; positivity
  refine ⟨η,Join.multiplier H (price D M N) B,M,N,hp,hu,hη,
    by unfold Join.multiplier; positivity,hM,hN,?_⟩
  filter_upwards [eventually_ge_atTop R₀,eventually_ge_atTop (2*price D M N*B)] with R hi hs
  have h₁ := hR.trans hi
  obtain ⟨w,v',f,g,u⟩ := hm R h₁
  obtain ⟨f',g',_⟩ := u a.w η hw.le (by linarith [h.freq.2]) hη.le
  have m : Modes R M N a.w η w v' := ⟨f,g,f',g'⟩
  refine ⟨h₁,w,v',m,fun z C hz => ?_⟩
  obtain ⟨P⟩ := controller h₁ hw.le hD hM hN hH (hS R hi) m hz hs
  exact P.bound_joint h₁ hw.le m hH v b

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.moving_at
