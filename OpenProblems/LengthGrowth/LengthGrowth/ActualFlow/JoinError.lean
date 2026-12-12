import LengthGrowth.ActualFlow.JoinCoeff
import LengthGrowth.ActualFlow.JoinSum
import LengthGrowth.ActualFlow.JoinCorrection
import LengthGrowth.ActualFlow.JoinVolterra

/-! Exact local commutators for both charts, including the moving cutoff.
The factor five comes from lifting the five scalar components to L². -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {L : ℝ → ℝ} {a w b : ℝ}

def cost (w b : ℝ) : ℝ := 120 * bound * (1 + |b| + |w|)

theorem cost_nonneg (w b : ℝ) : 0 ≤ cost w b := by
  have := bound_nonneg
  unfold cost
  positivity

structure LocalError (V : Submodule ℂ Jet) (L : ℝ → ℝ) (a w b : ℝ) where
  T : Time V →L[ℂ] Forcing
  norm : ‖T‖ ≤ cost w b / a
  formula : ∀ p : Time V, ∀ᵐ t ∂half, ⇑(T p t) =ᵐ[half]
    fun x => residual (L t) w b x (fun i => (p t).val i x)

theorem local_error (V : Submodule ℂ Jet) (hc : Continuous L) (ha : 1 ≤ a)
    (hL : ∀ t, a ≤ L t) (w b : ℝ) : Nonempty (LocalError V L a w b) := by
  have hl (t) := ha.trans (hL t)
  have hp : 0 < a := by linarith
  let C := 24 * bound * (1 + |b| + |w|)
  have hC : 0 ≤ C := by
    have := bound_nonneg
    unfold C
    positivity
  have hB (t x i) : |errCoeff (L t) w b x i| ≤ C / a :=
    (errCoeff_bound (hl t) w b x i).trans (div_le_div_of_nonneg_left hC hp (hL t))
  obtain ⟨T,ht,he⟩ := jet_mult V (fun t x => errCoeff (L t) w b x)
    (errCoeff_cont hc hl w b) (div_nonneg hC hp.le) hB
  refine ⟨T,ht.trans_eq ?_,fun p => ?_⟩
  · unfold C cost
    ring
  · filter_upwards [he p] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (residual_linear _ _ _ _ _).symm

def localPair (R : Reflect L) (e : LocalError domain L a w (-w))
    (f : LocalError evenDomain L a w 0) : ErrorMap :=
  (e.T.restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ (Time D) (Time E)) +
    ((R.T.comp f.T).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ (Time D) (Time E))

theorem local_pair_bound (R : Reflect L) (ha : 1 ≤ a)
    (e : LocalError domain L a w (-w)) (f : LocalError evenDomain L a w 0) :
    ‖localPair R e f‖ ≤ (cost w (-w) + cost w 0) / a := by
  have hp : 0 < a := by linarith
  have h₁ := cost_nonneg w (-w)
  have h₂ := cost_nonneg w 0
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [add_div,add_mul]
  change ‖e.T z.1 + R.T (f.T z.2)‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (e.T.le_opNorm _).trans
      (mul_le_mul e.norm (norm_fst_le z) (norm_nonneg _) (by positivity))
  · exact (R.T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) R.bound).trans
      ((f.T.le_opNorm _).trans (mul_le_mul f.norm (norm_snd_le z)
        (norm_nonneg _) (by positivity))))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.local_error
#print axioms LengthGrowth.RotatingFront.Rows.Join.local_pair_bound
