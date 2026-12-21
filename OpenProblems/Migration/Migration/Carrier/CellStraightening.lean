import Migration.Carrier.DissipativeCell

/-! # Simultaneous bounds for length, angle and tangent with one fixed length cap -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {D P t : ℝ}

theorem shape_bound (A : Slice) (a : A.Horizontal) (h : A.span ≤ π)
    {L : ℝ} (d : A.len ≤ L) : A.span^2 ≤ A.energy*L/2 ∧
    A.len - A.advance ≤ A.energy*L^2/16 ∧
    ∀ s, A.advance * ‖A.tangent s - 1‖^2 ≤ A.energy*L^2/2 := by
  have g := mul_le_mul_of_nonneg_left d A.energy_nn
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.len_pos.le d 2) A.energy_nn
  refine ⟨by linarith [A.span_square],by linarith [A.length_excess a h],fun s => ?_⟩
  linarith [A.tangent_control a s]

theorem History.geometry (h : History U P) (a : Inside U P) :
    ∃ D ∈ Ico 0 π, barrier D = (U 0).energy * P ∧
      let L := P / cos (D/2)
      ∀ t ≥ 0, (U t).span ≤ D ∧ P ≤ (U t).len ∧ (U t).len ≤ L ∧
        (U t).energy ≤ (U 0).energy * exp (-decay P D*t) ∧
        (U t).span^2 ≤ (U t).energy * L/2 ∧
        (U t).len - P ≤ (U t).energy * L^2/16 ∧
        ∀ s, P * ‖(U t).tangent s - 1‖^2 ≤ (U t).energy * L^2/2 := by
  obtain ⟨D,n,e,k⟩ := h.path.trapped a
  refine ⟨D,n,e,fun t r => ?_⟩
  obtain ⟨b,v⟩ := k t r
  have m := shape_bound _ (h.horizontal t r) (b.trans n.2.le) v
  have w := (U t).length_lower
  rw [h.fixed t r] at m w
  exact ⟨b,w,v,h.exp_bound n.2 (fun s l => (k s l).1) t r,m⟩

theorem History.energy_limit (h : History U P) (a : Inside U P) :
    Tendsto (fun t => (U t).energy) atTop (𝓝 0) := by
  obtain ⟨D,d,_,j⟩ := h.geometry a
  have v := decay_pos h.path.pos d
  have b : Tendsto (fun t => (U 0).energy * exp (-decay P D*t)) atTop (𝓝 0) := by
    have u := (tendsto_const_nhds (x := (U 0).energy)).mul (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos v)))
    simpa only [mul_zero,Function.comp_def,id_eq] using u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · exact Eventually.of_forall fun t => (U t).energy_nn
  filter_upwards [eventually_ge_atTop 0] with t r
  exact (j t r).2.2.2.1

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.History.geometry
#print axioms MigrationGeometry.Carrier.Slice.History.energy_limit
