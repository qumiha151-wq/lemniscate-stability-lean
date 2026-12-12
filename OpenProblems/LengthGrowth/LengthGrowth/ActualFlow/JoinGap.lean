import LengthGrowth.ActualFlow.JoinError
import LengthGrowth.ActualFlow.JoinCore
import LengthGrowth.ActualFlow.JoinCompact

/-! Turn off the compact perturbation before the charts meet. Its discarded
tail is small in operator norm by compactness, without a quantitative rate. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {L : ℝ → ℝ}
abbrev Gap (L : ℝ → ℝ) := Mult (fun t x => cutoff (L t) x - core (L t) x) 1

def gapOp (K : D →L[ℂ] H) (G : Gap L) : Time D →L[ℂ] Forcing :=
  G.T.comp (restrictTime.comp (K.compLpL 2 volume))

theorem gap_ae (K : D →L[ℂ] H) (G : Gap L) (p : Time D) :
    ∀ᵐ t ∂half, ⇑(gapOp K G p t) =ᵐ[half] fun x =>
      ((cutoff (L t) x - core (L t) x : ℝ) : ℂ) * K (p t) x := by
  filter_upwards [G.formula (restrictTime (K.compLp p)),restrictTime_ae (K.compLp p),
    ae_restrict_of_ae (K.coeFn_compLp p)] with t ht he ha
  rw [he,ha] at ht
  exact ht

def gapPair (K : D →L[ℂ] H) (G : Gap L) : ErrorMap :=
  ((gapOp K G).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ (Time D) (Time E))

theorem gap_small (K : D →L[ℂ] H) (hk : IsCompactOperator K)
    {ε : ℝ} (he : 0 < ε) : ∃ N : ℝ, 1 ≤ N ∧ ∀ {L : ℝ → ℝ},
      (∀ t, N ≤ L t) → ∀ G : Gap L, ‖gapPair K G‖ ≤ ε := by
  obtain ⟨r,hr,ht⟩ := compact_tail K hk he
  refine ⟨8*r,by linarith,fun {L} hL G => ?_⟩
  have h (p : Time D) : ‖gapOp K G p‖ ≤ ε * ‖p‖ := by
    let v : Lp D 2 half := ((Lp.memLp p).restrict (Ioi 0)).toLp _
    have hv : ⇑v =ᵐ[half] ⇑p := MemLp.coeFn_toLp _
    have hn : ‖v‖ ≤ ‖p‖ := by
      rw [Lp.norm_def,eLpNorm_congr_ae hv,Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp p).2.ne (eLpNorm_restrict_le _ _ _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn he.le)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [gap_ae K G p,hv] with t h₁ h₂
    rw [h₂]
    apply ht
    filter_upwards [h₁] with x hx
    rw [hx]
    constructor
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (gap_le _ _)
    · intro hx'
      rw [gap_zero (by linarith [hL t] : 1 ≤ L t) (by linarith [hL t] : x ≤ L t/8),
        Complex.ofReal_zero,zero_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ he.le
  intro z
  exact (h z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) he.le)

def total (R : Reflect L) (K : D →L[ℂ] H) (G : Gap L) {a w : ℝ}
    (e : LocalError domain L a w (-w)) (f : LocalError evenDomain L a w 0) : ErrorMap :=
  localPair R e f + gapPair K G

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.gap_small
