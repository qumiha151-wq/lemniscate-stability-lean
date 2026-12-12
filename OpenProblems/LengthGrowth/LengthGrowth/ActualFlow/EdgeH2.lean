import LengthGrowth.ActualFlow.EdgeTrace
import LengthGrowth.ActualFlow.EdgeGreen
import LengthGrowth.ActualFlow.EdgeDissipation

/-! A common H² time-trace estimate on both half-line charts, for the
weighted functions. No time derivative of a spatial derivative occurs. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

variable {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ} {g : Forcing}
  {p : Time V} {q : Time H}

theorem rate_bound (η : ℝ) (p : Time V) (q : Time H) :
    ‖(rate_mem η p q).toLp _‖ ≤ ‖q‖ + |η| * ‖p‖ := by
  let J := readJet V 0
  have hn : ‖J.compLp p‖ ≤ ‖p‖ := by
    apply le_trans ((J.compLpL 2 (volume : Measure ℝ)).le_opNorm p)
    exact mul_le_of_le_one_left (norm_nonneg _)
      (J.norm_compLpL_le.trans (readJet_bound _ _))
  have e : (rate_mem η p q).toLp _ = q + η • J.compLp p := by
    apply Lp.ext
    filter_upwards [(rate_mem η p q).coeFn_toLp,Lp.coeFn_add q (η • J.compLp p),
      Lp.coeFn_smul η (J.compLp p),J.coeFn_compLp p] with t he h₀ h₁ h₂
    rw [he,h₀,Pi.add_apply,h₁,Pi.smul_apply,h₂]
    rfl
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (abs_nonneg _))

def LowTrace (p : Time V) (U : ℝ → Fin 3 → H) : Prop :=
  Continuous U ∧ ∀ᵐ t ∂volume, ∀ i : Fin 3,
    U t i = (p t).val (Fin.castLE (by decide : 3 ≤ 5) i)

theorem Response.h2 [CompleteSpace V] (h : Response A η g p q) (green : Green V) :
    ∃ U : ℝ → Fin 3 → H, LowTrace p U ∧ ∀ t,
      ‖U t‖ ≤ ‖q‖ + (1 + |η|) * ‖p‖ := by
  have each (i : Fin 3) :
      ∃ b : ℝ → H, Continuous b ∧
        b =ᵐ[volume] (fun t => (p t).val (Fin.castLE (by decide : 3 ≤ 5) i)) ∧
        ∀ t, ‖b t‖ ≤ ‖q‖ + (1 + |η|) * ‖p‖ := by
    obtain ⟨K,hK,hg⟩ := green i
    obtain ⟨b,hb,ha,he⟩ := weak_trace (readJet V 0) _ K hg
      (Lp.memLp p) (rate_mem η p q) h.weak
    refine ⟨b,hb,ha,fun t => ?_⟩
    specialize he t
    rw [Lp.toLp_coeFn] at he
    have hs : ‖b t‖ ^ 2 ≤ 2 * (‖q‖ + |η| * ‖p‖) * 1 * ‖p‖ := by
      refine he.trans ?_
      have hv := rate_bound η p q
      gcongr
    have hn : 0 ≤ ‖q‖ + (1 + |η|) * ‖p‖ := by positivity
    apply le_of_sq_le_sq _ hn
    exact hs.trans (by nlinarith [sq_nonneg (‖q‖ + |η| * ‖p‖),sq_nonneg ‖p‖])
  choose b hb ha he using each
  refine ⟨fun t i => b i t,⟨continuous_pi hb,ae_all_iff.mpr ha⟩,fun t => ?_⟩
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => he i t

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.Response.h2
