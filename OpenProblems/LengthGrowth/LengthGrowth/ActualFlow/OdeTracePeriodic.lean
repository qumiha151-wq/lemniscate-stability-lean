import LengthGrowth.ActualFlow.OdeTraceSmooth
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.MeanValue

/-! Periodic vector fields yield a global, orientation-preserving
bijection of the real line at each time, commuting with deck shifts. -/

noncomputable section
open Set Filter
open scoped NNReal
namespace LengthGrowth.RotatingFront.Rows.Join

variable {V Z : ℝ → ℝ → ℝ} {p : ℝ}

private theorem odePeriodicBound (hc : Continuous (Function.uncurry V)) (hp : 0 < p)
    (hV : ∀ t, Function.Periodic (V t) p) (T : ℝ) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc (-T) T, ∀ x, ‖V t x‖ ≤ C := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := -T) (b := T)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := p))).bddAbove_image hc.norm.continuousOn
  refine ⟨⟨|B|,abs_nonneg _⟩,?_⟩
  intro t ht x
  obtain ⟨y,hy,he⟩ := (hV t).exists_mem_Ico₀ hp x
  rw [he]
  exact (hB (mem_image_of_mem _ (show (t,y) ∈ Icc (-T) T ×ˢ Icc (0:ℝ) p from
    ⟨ht,Ico_subset_Icc_self hy⟩))).trans (le_abs_self B)

theorem odeData_of_periodic (h : OdeSpace 1 V) (hp : 0 < p)
    (hV : ∀ t, Function.Periodic (V t) p) : OdeData V := by
  obtain ⟨D,hd,hD⟩ := h.step
  have hper : ∀ t, Function.Periodic (D t) p := by
    intro t x
    have h₀ := (hd t (x+p)).comp x ((hasDerivAt_id' x).add_const p)
    rw [mul_one] at h₀
    have hi : HasDerivAt (V t) (D t (x+p)) x :=
      h₀.congr_of_eventuallyEq (Eventually.of_forall fun y => (hV t y).symm)
    exact hi.unique (hd t x)
  refine ⟨h.base,fun T _ => ?_⟩
  obtain ⟨L,hL⟩ := odePeriodicBound h.base hp hV T
  obtain ⟨K,hK⟩ := odePeriodicBound hD.base hp hper T
  refine ⟨L,K,fun t ht => ⟨hL t ht,?_⟩⟩
  apply lipschitzWith_of_nnnorm_deriv_le (fun z => (hd t z).differentiableAt)
  intro z
  rw [(hd t z).deriv]
  exact hK t ht z

theorem OdeTrace.strictMono (h : OdeTrace V Z) (hv : OdeSpace 1 V) (t : ℝ) :
    StrictMono (Z t) := by
  obtain ⟨D,hd,hD⟩ := hv.step
  exact strictMono_of_deriv_pos (h.jacobian_pos hD.base hd t)

theorem OdeTrace.bijective (h : OdeTrace V Z) (hv : OdeSpace 1 V)
    (hp : 0 < p) (hV : ∀ t, Function.Periodic (V t) p) (t : ℝ) :
    Function.Bijective (Z t) := by
  refine ⟨(h.strictMono hv t).injective,?_⟩
  have hd := odeData_of_periodic hv hp hV
  have hs (t : ℝ) : Function.Periodic (fun x => Z t x - x) p := by
    intro x
    simp only [h.shift hd hV]
    ring
  have hc : Continuous (Function.uncurry (fun t x => Z t x - x)) := h.cont.sub continuous_snd
  obtain ⟨C,hC⟩ := odePeriodicBound hc hp hs |t|
  have hb (x : ℝ) : |Z t x - x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC t (abs_le.mp le_rfl) x
  intro y
  have hle : y - C ≤ y + C := by linarith [C.coe_nonneg]
  have hl : Z t (y - C) ≤ y := by linarith [(abs_le.mp (hb (y - C))).2]
  have hr : y ≤ Z t (y + C) := by linarith [(abs_le.mp (hb (y + C))).1]
  obtain ⟨x,_,he⟩ := intermediate_value_Icc hle (h.cont.uncurry_left t).continuousOn
    (show y ∈ Icc (Z t (y-C)) (Z t (y+C)) from ⟨hl,hr⟩)
  exact ⟨x,he⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.odeData_of_periodic
#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.strictMono
#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.bijective

