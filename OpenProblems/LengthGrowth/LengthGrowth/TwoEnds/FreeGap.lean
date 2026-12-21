import LengthGrowth.TwoEnds.MovingGap

/-! # Uniform smallness of the compact correction on an expanding gap -/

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

def movingGap (T : Free →L[ℂ] H) (G : Gap L) : Time Free →L[ℂ] Forcing :=
  G.T.comp (restrictTime.comp (T.compLpL 2 volume))

theorem movingGap_ae (T : Free →L[ℂ] H) (G : Gap L) (p : Time Free) :
    ∀ᵐ t ∂half, ⇑(movingGap T G p t) =ᵐ[half] fun x => jump (L t) x * T (p t) x := by
  filter_upwards [G.formula (restrictTime (T.compLp p)),restrictTime_ae (T.compLp p),
    ae_restrict_of_ae (T.coeFn_compLp p)] with t ht he ha
  rw [he,ha] at ht
  exact ht

theorem movingGap_small (T : Free →L[ℂ] H) (h : IsCompactOperator T) {ε : ℝ} (e : 0 < ε) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ {L : ℝ → ℝ}, (∀ t, N ≤ L t) → ∀ G : Gap L, ‖movingGap T G‖ ≤ ε := by
  obtain ⟨N,n,i⟩ := compact_gap T h e
  refine ⟨N,n,fun {L} hl G => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ e.le
  intro p
  let v := ((Lp.memLp p).restrict (Ioi 0)).toLp _
  have hv : ⇑v =ᵐ[half] ⇑p := MemLp.coeFn_toLp _
  have hn : ‖v‖ ≤ ‖p‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae hv,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp p).2.ne (eLpNorm_restrict_le _ _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn e.le)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [movingGap_ae T G p,hv] with t h₁ h₂
  rw [h₂]
  exact i _ (hl t) _ _ h₁

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.movingGap_ae
#print axioms LengthGrowth.TwoEnds.movingGap_small
