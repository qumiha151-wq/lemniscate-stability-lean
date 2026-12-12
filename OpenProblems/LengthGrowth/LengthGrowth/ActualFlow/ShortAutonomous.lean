import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exponential estimates for arbitrary smooth observations along autonomous orbits. -/

noncomputable section
open scoped ContDiff

namespace LengthGrowth.RotatingFront

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : E → E} {p : E} {ν : ℝ} {y : ℝ → E}

/-- Differentiation along the flow preserves the space of smooth maps
vanishing at the equilibrium, even without assuming an a priori smooth orbit. -/
theorem autonomous_jet (hf : ContDiff ℝ ∞ f) (hp : f p = 0)
    (hy : ∀ t, HasDerivAt y (f (y t)) t)
    {g : E → Z} (hg : ContDiff ℝ ∞ g) (hz : g p = 0) (n : ℕ) :
    ∃ T : E → Z, ContDiff ℝ ∞ T ∧ T p = 0 ∧ iteratedDeriv n (g ∘ y) = T ∘ y := by
  induction n with
  | zero => exact ⟨g,hg,hz,iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨T,hT,_,eq⟩ := ih
    refine ⟨fun x => fderiv ℝ T x (f x),?_,?_,?_⟩
    · exact (hT.fderiv_right (by simp)).clm_apply hf
    · simp only [hp,map_zero]
    · rw [iteratedDeriv_succ,eq]
      funext t
      exact (((hT.differentiable (by simp)) (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)).deriv

variable [FiniteDimensional ℝ E]

/-- A smooth map vanishing at the equilibrium and all its time derivatives
inherit the rate of the orbit. Only the multiplicative constant may change. -/
theorem autonomous_decay_map (hf : ContDiff ℝ ∞ f) (hp : f p = 0)
    (hy : ∀ t, HasDerivAt y (f (y t)) t) (hν : 0 < ν)
    (hdec : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y t - p‖ ≤ C * Real.exp (-ν*t))
    {g : E → Z} (hg : ContDiff ℝ ∞ g) (hz : g p = 0) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv n (fun u => g (y u)) t‖ ≤ C * Real.exp (-ν*t) := by
  obtain ⟨T,hT,hTp,eq⟩ := autonomous_jet hf hp hy hg hz n
  obtain ⟨C,hC⟩ := hdec
  have h0 : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  obtain ⟨K,hK⟩ := hT.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall p C) (isCompact_closedBall p C)
  refine ⟨(K:ℝ)*C,?_⟩
  intro t ht
  have hyb : y t ∈ Metric.closedBall p C := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (hC t ht).trans (mul_le_of_le_one_right h0
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) ht)))
  have h := hK.dist_le_mul _ hyb _ (Metric.mem_closedBall_self h0)
  rw [hTp,dist_zero_right,dist_eq_norm] at h
  change ‖iteratedDeriv n (g ∘ y) t‖ ≤ _
  rw [eq,Function.comp_apply,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (hC t ht) K.coe_nonneg)

theorem autonomous_decay (hf : ContDiff ℝ ∞ f) (hp : f p = 0)
    (hy : ∀ t, HasDerivAt y (f (y t)) t) (hν : 0 < ν)
    (hdec : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y t - p‖ ≤ C * Real.exp (-ν*t)) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv n (fun u => y u - p) t‖ ≤ C * Real.exp (-ν*t) :=
  autonomous_decay_map hf hp hy hν hdec (g:=fun x => x-p)
    (contDiff_id.sub contDiff_const) (sub_self p) n

theorem autonomous_observe (hf : ContDiff ℝ ∞ f) (hp : f p = 0)
    (hy : ∀ t, HasDerivAt y (f (y t)) t) (hν : 0 < ν)
    (hdec : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y t - p‖ ≤ C * Real.exp (-ν*t))
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hz : g p = 0) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv n (fun u => g (y u)) t| ≤ C * Real.exp (-ν*t) := by
  simpa only [Real.norm_eq_abs] using autonomous_decay_map hf hp hy hν hdec hg hz n

end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.autonomous_decay
#print axioms LengthGrowth.RotatingFront.autonomous_observe
