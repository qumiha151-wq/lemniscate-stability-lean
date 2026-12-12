import LengthGrowth.ActualFlow.ReadEnergyLift

/-! Uniform weighted energy and difference estimates for every spatial
component, including the highest derivative. -/

noncomputable section
open MeasureTheory Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

private theorem read_size (h : ReadBounds R M N a.w η w v)
    {T : Targets →L[ℝ] Forcing} (hT : ‖T‖ ≤ 4 * readFactor M N C / Real.sqrt R)
    {Y : Fields} {U : Fin 3 → H} {z : Targets} {B : ℝ}
    (hb : ‖Y‖ + ‖U‖ + ‖z‖ / Real.sqrt R ≤ 2*K*B) (i : Fin 5) :
    ‖Y.1 i + T z‖ ≤ 2 * readCost K M N C * B := by
  have hM := h.mass
  have hN := h.circle
  have hc : 1 ≤ 4 * readFactor M N C := by
    unfold readFactor
    linarith [show 0 ≤ (1+|C|)*N by positivity]
  have hs := (norm_le_pi_norm Y.1 i).trans (norm_fst_le Y)
  have ht : ‖T z‖ ≤ 4 * readFactor M N C * (‖z‖ / Real.sqrt R) :=
    ((T.le_of_opNorm_le hT) z).trans_eq (by ring)
  refine (norm_add_le _ _).trans ((add_le_add hs ht).trans ?_)
  have hd : ‖Y‖ + ‖z‖ / Real.sqrt R ≤ 2*K*B := by linarith [norm_nonneg U]
  have hj := mul_le_mul_of_nonneg_left hd (zero_le_one.trans hc)
  unfold readCost
  linarith only [hj, mul_le_mul_of_nonneg_right hc (norm_nonneg Y)]

namespace Response

variable (P : Response a R η C K ρ k w v)

theorem pathJet_energy (h : ReadBounds R M N a.w η w v) (g : Forcing)
    (hg : smallForce R ρ g) (i : Fin 5) :
    Integrable (fun t => (Real.exp (η*t) *
      endNorm (lengthAt R a.w t) (P.pathJet g t i))^2) half ∧
    (∫ t, (Real.exp (η*t) * endNorm (lengthAt R a.w t) (P.pathJet g t i))^2 ∂half) ≤
      (2 * readCost K M N C * (‖g‖ + |position R k| / Real.sqrt R))^2 := by
  obtain ⟨T,hT,he⟩ := P.pathJet_rep h i
  obtain ⟨hi,hb⟩ := (he g).energy (P.pathJet_meas h.modes g i)
  exact ⟨hi, hb.trans (pow_le_pow_left₀ (norm_nonneg _) (read_size h hT (P.bound g hg 0) i) 2)⟩

theorem pathJet_energy_diff (h : ReadBounds R M N a.w η w v) (g j : Forcing)
    (hg : smallForce R ρ g) (hj : smallForce R ρ j) (i : Fin 5) :
    Integrable (fun t => (Real.exp (η*t) *
      endNorm (lengthAt R a.w t) (P.pathJet g t i - P.pathJet j t i))^2) half ∧
    (∫ t, (Real.exp (η*t) * endNorm (lengthAt R a.w t)
      (P.pathJet g t i - P.pathJet j t i))^2 ∂half) ≤
      (2 * readCost K M N C * ‖g-j‖)^2 := by
  obtain ⟨T,hT,he⟩ := P.pathJet_rep h i
  have hm : Measurable (Function.uncurry ((fun t => P.pathJet g t i) - (fun t => P.pathJet j t i))) := by
    have eq : Function.uncurry ((fun t => P.pathJet g t i) - (fun t => P.pathJet j t i)) =
        Function.uncurry (fun t => P.pathJet g t i) - Function.uncurry (fun t => P.pathJet j t i) := by
      funext p; cases p; rfl
    rw [eq]
    exact (P.pathJet_meas h.modes g i).sub (P.pathJet_meas h.modes j i)
  obtain ⟨hi,hb⟩ := ((he g).sub (he j)).energy hm
  have hq := read_size h hT (P.lip g j hg hj 0) i
  rw [map_sub, Prod.fst_sub, Pi.sub_apply] at hq
  rw [add_sub_add_comm] at hb
  exact ⟨hi, hb.trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)⟩

end Response
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.pathJet_energy
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.pathJet_energy_diff
