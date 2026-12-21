import LengthGrowth.TwoEnds.FreeDomain
import LengthGrowth.ActualFlow.JoinGap

/-! # Strong decay of the window gap and norm decay after a compact operator -/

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

def jump (l x : ℝ) : ℂ := Complex.ofReal (cutoff l x - core l x)

theorem jump_cont (l : ℝ) : Continuous (jump l) := by
  have h := χ_smooth.continuous
  unfold jump core cutoff
  fun_prop

theorem jump_norm (l x : ℝ) : ‖jump l x‖ ≤ 1 := by
  rw [jump,Complex.norm_real,Real.norm_eq_abs]
  exact gap_le l x

theorem jump_decay (R : ℝ → H →L[ℂ] H)
    (e : ∀ l (f : H), ⇑(R l f) =ᵐ[half] fun x => jump l x * f x) (f : H) :
    Tendsto (fun l => ‖R l f‖) atTop (𝓝 0) := by
  let B (x : ℝ) := ‖f x‖ ^ 2
  let G (l x : ℝ) := ‖jump l x * f x‖ ^ 2
  have i : Integrable B half :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  have g (l : ℝ) : ‖R l f‖^2 = ∫ x, G l x ∂half := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e l f] with x hx
    rw [real_inner_self_eq_norm_sq,hx]
  have m (l : ℝ) : AEStronglyMeasurable (G l) half :=
    ((jump_cont l).aestronglyMeasurable.mul (Lp.memLp f).1).norm.pow 2
  have b (l x : ℝ) : ‖G l x‖ ≤ B x := by
    unfold G B
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (jump_norm l x)) _
  have k (x : ℝ) : Tendsto (fun l => G l x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (8*x),eventually_ge_atTop (1:ℝ)] with l hl h₁
    unfold G jump
    rw [gap_zero h₁ (show x ≤ l/8 by linarith)]
    simp
  have z := tendsto_integral_filter_of_dominated_convergence (F := G) (f := fun _ => (0:ℝ))
    B (Eventually.of_forall m) (Eventually.of_forall fun l => ae_of_all _ (b l)) i (ae_of_all _ k)
  simpa only [← g,integral_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using z.sqrt

theorem compact_gap {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] H) (h : IsCompactOperator T) {ε : ℝ} (e : 0 < ε) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ l ≥ N, ∀ d, ∀ f : H,
      (⇑f =ᵐ[half] fun x => jump l x * T d x) → ‖f‖ ≤ ε * ‖d‖ := by
  choose R b u using fun l => coeff (jump l) (jump_cont l) zero_le_one (jump_norm l)
  obtain ⟨N,k⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((compact_post T h R b (jump_decay R u)).eventually (gt_mem_nhds e)))
  refine ⟨N,(k N le_rfl).1,fun l hl d f ef => ?_⟩
  rw [show f = R l (T d) from Lp.ext (ef.trans (u l (T d)).symm)]
  exact (R l |>.comp T).le_of_opNorm_le (k l hl).2.le d

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.jump_decay
#print axioms LengthGrowth.TwoEnds.compact_gap
