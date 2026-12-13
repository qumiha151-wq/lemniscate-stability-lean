import LengthGrowth.ActualFlow.LoopMetric

/-! A spatially smooth family of closed immersions in constant-speed
coordinates. The normal velocity is the free elastic velocity. The
length here is the integral of the actual Euclidean speed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}
open scoped ContDiff

open Asymptotics

theorem growth_diverges {L : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun t : ℝ => L t / (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => L t / t^((1:ℝ)/4)) atTop atTop := by
  have hv := Real.tendsto_log_atTop.atTop_mul_pos hc h
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp := Real.log_pos ht
  change Real.log t * (L t / (t^((1:ℝ)/4) * Real.log t)) = _
  rw [← div_div, mul_div_cancel₀ _ hp.ne']

theorem growth_not_bigO {L : ℝ → ℝ}
    (h : Tendsto (fun t : ℝ => L t / t^((1:ℝ)/4)) atTop atTop) :
    ¬ (L =O[atTop] (fun t : ℝ => t^((1:ℝ)/4))) := by
  intro he
  obtain ⟨c,hc⟩ := he.bound
  obtain ⟨t,hu,hl,ht⟩ := (hc.and ((h.eventually (eventually_gt_atTop c)).and
    (eventually_gt_atTop (0:ℝ)))).exists
  have hp : 0 < t^((1:ℝ)/4) := by positivity
  change c < L t / t^((1:ℝ)/4) at hl
  simp only [Real.norm_eq_abs,abs_of_pos hp] at hu
  exact (not_lt.mpr ((le_abs_self _).trans hu)) ((lt_div_iff₀ hp).mp hl)

theorem UnitFlow.physical_limit (h : UnitFlow R ω₀ l W Q) :
    Tendsto (fun t : ℝ => planeLength (physX l W t) (physY l W t) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * ω₀)) := by
  refine (h.asymptotic (Real.exp 2)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [h.physical.length ht,physSpeed,loopScale_eq ht,loopClock,mul_assoc]

theorem normal_growth_exists :
    ∃ (X Y θ K A : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (c : ℝ),
      NormalLoop X Y θ K A v ∧ 0 < c ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
        (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) / t^((1:ℝ)/4)) atTop atTop ∧
      ¬ ((fun t => planeLength (X t) (Y t)) =O[atTop] (fun t : ℝ => t^((1:ℝ)/4))) := by
  obtain ⟨ω₀,hw,_,h⟩ := unit_flow_exists
  obtain ⟨R,_,l,W,Q,hs⟩ := h.exists
  have hp : 0 < 2 * (2:ℝ)^((1:ℝ)/4) * ω₀ := by positivity
  have hd := growth_diverges (L := fun t => planeLength (physX l W t) (physY l W t))
    hp hs.physical_limit
  exact ⟨_,_,_,_,_,_,_,hs.physical,hp,hs.physical_limit,hd,growth_not_bigO hd⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.normal_growth_exists
