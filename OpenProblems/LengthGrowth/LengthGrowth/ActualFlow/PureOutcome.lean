import LengthGrowth.ActualFlow.PureTime

/-! Length growth for a closed immersed plane curve with zero turning
and *purely normal* free elastic velocity. There are no assumptions on
the profile, linear solver, forcing or solution in the final statement. -/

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

theorem free_growth_exists :
    ∃ (X Y θ K P S V : ℝ → ℝ → ℝ) (c : ℝ),
      FreeLoop X Y θ K P S V ∧ 0 < c ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
        (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) / t^((1:ℝ)/4)) atTop atTop ∧
      ¬ ((fun t => planeLength (X t) (Y t)) =O[atTop] (fun t : ℝ => t^((1:ℝ)/4))) := by
  obtain ⟨ω₀,hw,_,h⟩ := unit_flow_exists
  obtain ⟨R,_,l,W,Q,hs⟩ := h.exists
  obtain ⟨Z,hz,hl⟩ := hs.labels_exist
  have hf := hs.pure_flow hz hl
  let X := relabel (physX l W) (pureZ Z)
  let Y := relabel (physY l W) (pureZ Z)
  let c := 2 * (2:ℝ)^((1:ℝ)/4) * ω₀
  have hp : 0 < c := by unfold c; positivity
  have he : Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) := by
    refine hs.physical_limit.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold X Y
    rw [hl.length hf ht,hs.physical.length ht]
  have hd := growth_diverges (L := fun t => planeLength (X t) (Y t)) hp he
  exact ⟨X,Y,_,_,_,_,_,c,hf,hp,he,hd,growth_not_bigO hd⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.free_growth_exists
