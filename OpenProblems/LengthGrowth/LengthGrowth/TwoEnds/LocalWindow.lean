import LengthGrowth.TwoEnds.LowObservation
import LengthGrowth.ActualFlow.ReadSobolev

/-! # A unit interval estimate that allows arbitrary center traces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


variable {f g : H} {Y : Fields} {p : ℝ → LowJet} {i : Fin 2}

theorem local_window (hl : 1 ≤ l) (hs : s ∈ Icc 0 l) :
    ∃ b : ℝ, 0 ≤ b ∧ b+1 ≤ l ∧ s ∈ Icc b (b+1) :=
  ⟨max 0 (s-1),le_max_left _ _,by
    rcases le_total 0 (s-1) with h|h
    · rw [max_eq_right h]
      linarith [hs.2]
    rw [max_eq_left h]
    linarith, max_le hs.1 (by linarith),by linarith [le_max_right (0:ℝ) (s-1)]⟩

theorem observe_bound (hl : 1 ≤ l) (e : ReadsOn l (observe f g) f) (hs : s ∈ Icc 0 l) :
    |observe f g s| ≤ ‖f‖ + ‖g‖ := by
  obtain ⟨b,hb,hL,hu,hv⟩ := local_window hl hs
  have hi : b ≤ b+1 := by linarith
  obtain ⟨u,v⟩ := interval_L2 (Lp.memLp f) hb hi
  rw [add_sub_cancel_left,sqrt_one,one_mul,Lp.toLp_coeFn] at v
  have c : Continuous (observe f g) :=
    observe_cont.comp ((continuous_const (y := (f,g))).prodMk continuous_id')
  have j : (∫ x in b..b+1, observe f g x) = (∫ x in b..b+1, f x).re := by
    refine Eq.trans (intervalIntegral.integral_congr_ae_restrict ?_)
      (Complex.reCLM.intervalIntegral_comp_comm u)
    rw [uIoc_of_le hi]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hb hL) le_rfl) e
  have h : ‖∫ x in b..b+1, observe f g s - observe f g x‖ ≤ ‖g‖ * |b+1-b| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hi] at hx
    rw [Real.norm_eq_abs,observe,observe,add_sub_add_left_eq_sub]
    refine (read_holder g s x).trans ?_
    rw [max_eq_left hs.1,max_eq_left (hb.trans hx.1.le)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact sqrt_le_one.mpr (abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _),
    intervalIntegral.integral_const,add_sub_cancel_left,one_smul,j,abs_one,mul_one] at h
  rw [← Real.norm_eq_abs]
  exact (norm_le_norm_sub_add (observe f g s) _).trans
    ((add_le_add h ((Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm _).trans v))).trans_eq (add_comm _ _))

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.observe_bound
