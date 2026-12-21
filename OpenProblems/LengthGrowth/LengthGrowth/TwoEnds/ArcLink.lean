import LengthGrowth.TwoEnds.ReferenceEvolution
import LengthGrowth.ActualFlow.ReadSegment

/-! # Calculus for absolutely continuous rows on a single arm -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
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

namespace Arc
variable {f g p q : ℝ → ℝ}

structure Link (l : ℝ) (f g : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f 0 l
  rate : ∀ᵐ s ∂endMeasure l, HasDerivAt f (g s) s

theorem from_primitive (hl : 0 ≤ l) (hi : IntervalIntegrable g volume 0 l)
    (e : ∀ s ∈ Icc 0 l, f s - f 0 = ∫ r in (0:ℝ)..s, g r) :
    Link l f g := by
  have k (s : ℝ) (hs : s ∈ Icc 0 l) := (sub_eq_iff_eq_add.mp (e s hs))
  constructor
  · have h := hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    rw [absolutelyContinuousOnInterval_iff] at h ⊢
    intro ε hε
    obtain ⟨δ,d,j⟩ := h ε hε
    refine ⟨δ,d,fun E a b => lt_of_eq_of_lt ?_ (j E a b)⟩
    apply Finset.sum_congr rfl
    intro i ii
    obtain ⟨hx,hy⟩ := a.1 i ii
    rw [uIcc_of_le hl] at hx hy
    rw [k _ hx,k _ hy,dist_add_right]
  · unfold endMeasure
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with s d hs
    have r : s ∈ uIcc 0 l := by rw [uIcc_of_le hl]; exact Ioo_subset_Icc_self hs
    apply ((d r 0 left_mem_uIcc).add_const (f 0)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy using k y (Ioo_subset_Icc_self hy)

theorem from_segment {F G : ℝ → ℂ} (hl : 0 ≤ l) (h : Segment l F G) (c : ℝ) :
    Link l (fun s => c*(F s).re) (fun s => c*(G s).re) := by
  have j := (h 0 l le_rfl hl le_rfl).1
  have r : IntervalIntegrable (fun s => (G s).re) volume 0 l :=
    intervalIntegrable_iff.mpr (intervalIntegrable_iff.mp j).re
  apply from_primitive hl (r.const_mul c)
  intro s hs
  rw [← mul_sub,h.real_primitive hs,intervalIntegral.integral_const_mul]

theorem regular (d : ∀ s, HasDerivAt f (g s) s) (h : Continuous g) (l : ℝ) :
    Link l f g := by
  have e : deriv f = g := funext fun x => (d x).deriv
  have j : ContDiff ℝ 1 f :=
    contDiff_one_iff_deriv.mpr ⟨fun s => (d s).differentiableAt,by rwa [e]⟩
  exact ⟨j.contDiffOn.absolutelyContinuousOnInterval,Eventually.of_forall d⟩

theorem ac_const (l c : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 l :=
  (contDiff_const (𝕜 := ℝ) (n := 1)).contDiffOn.absolutelyContinuousOnInterval

theorem ac_pow (h : AbsolutelyContinuousOnInterval f 0 l) (i : ℕ) :
    AbsolutelyContinuousOnInterval (fun s => f s ^ i) 0 l := by
  induction i with
  | zero => simp only [pow_zero]; exact ac_const _ _
  | succ i ih => simp only [pow_succ]; exact ih.mul h

end Arc
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Arc.from_segment
#print axioms LengthGrowth.TwoEnds.Motion.Arc.regular
