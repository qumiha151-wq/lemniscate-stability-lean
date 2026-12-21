import LengthGrowth.TwoEnds.ArcRows

/-! # Differentiation and absolute continuity of the chart and stationary profile -/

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

theorem Link.replace (h : Link l f g) (hl : 0 ≤ l) (e : EqOn p f (Icc 0 l))
    (d : EqOn q g (Icc 0 l)) : Link l p q := by
  constructor
  · have k := h.ac
    rw [absolutelyContinuousOnInterval_iff] at k ⊢
    intro ε hε
    obtain ⟨δ,r,j⟩ := k ε hε
    refine ⟨δ,r,fun E a b => lt_of_eq_of_lt ?_ (j E a b)⟩
    apply Finset.sum_congr rfl
    intro i ii
    obtain ⟨hx,hy⟩ := a.1 i ii
    rw [uIcc_of_le hl] at hx hy
    rw [e hx,e hy]
  · have v := h.rate
    unfold endMeasure at v ⊢
    rw [← restrict_Ioo_eq_restrict_Ioc] at v ⊢
    filter_upwards [v,ae_restrict_mem measurableSet_Ioo] with s j hs
    rw [d (Ioo_subset_Icc_self hs)]
    apply j.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using e (Ioo_subset_Icc_self hr)

theorem Link.integral (h : Link l f g) (hl : 0 ≤ l) :
    (∫ r in Ioc 0 l, g r) = f l - f 0 := by
  rw [← h.ac.integral_deriv_eq_sub,intervalIntegral.integral_of_le hl]
  exact integral_congr_ae (h.rate.mono fun _ k => k.deriv.symm)

theorem Link.integrable (h : Link l f g) (hl : 0 ≤ l) : IntegrableOn g (Ioc 0 l) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp h.ac.intervalIntegrable_deriv).congr
    (h.rate.mono fun _ k => k.deriv)

end Arc
open Arc Chart Differential
namespace Shape
variable {b : ℝ} {V : Fin 5 → ℝ → ℝ}

structure Allowed (l b : ℝ) : Prop where
  length : 1 ≤ l
  small : |b| * Join.bound ≤ 1/2

def z (l b s : ℝ) := (jac l b s)⁻¹

theorem Allowed.nonzero (h : Allowed l b) (s : ℝ) : jac l b s ≠ 0 :=
  ((by norm_num : (0:ℝ) < 1/2).trans_le (positive h.length h.small s)).ne'

theorem Allowed.dz (h : Allowed l b) (s : ℝ) :
    HasDerivAt (z l b) (-change 2 l b s*z l b s^2) s := inverse_rule (h.nonzero s)

theorem change_cont (i : ℕ) (l b : ℝ) : Continuous (change i l b) :=
  continuous_iff_continuousAt.mpr fun s => (change_rule i l b s).continuousAt

theorem ac_change (i : ℕ) (l b : ℝ) : AbsolutelyContinuousOnInterval (change i l b) 0 l :=
  (regular (change_rule i l b) (change_cont (i+1) l b) l).ac

theorem Allowed.ac (h : Allowed l b) : AbsolutelyContinuousOnInterval (z l b) 0 l := by
  have c := continuous_iff_continuousAt.mpr fun s => (h.dz s).continuousAt
  exact (regular h.dz ((change_cont 2 l b).neg.mul (c.pow 2)) l).ac

def K (a : Profile) (l : ℝ) (i : ℕ) := iteratedDeriv i (truncated a l)

theorem profile (a : Profile) (l : ℝ) (i : ℕ) :
    Link l (K a l i) (K a l (i+1)) := by
  have k := contDiff_infty.mp (truncated_smooth a l) (i+1)
  refine regular ?_ (k.continuous_iteratedDeriv _ le_rfl) _
  rw [Nat.cast_add,Nat.cast_one] at k
  intro s
  simp only [K,iteratedDeriv_succ]
  exact (k.differentiable_iteratedDeriv' i s).hasDerivAt

theorem Allowed.fixed (h : Allowed l b) (a : Profile) (s : ℝ) (i : ℕ) :
    jac l b s * K a l (i+1) s = K a l (i+1) s := by
  have k := congrArg (jac l b s * ·) (fixed_profile a h.length b s i)
  rw [← mul_assoc,mul_inv_cancel₀ (h.nonzero s),one_mul] at k
  exact k.symm

end Shape
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Arc.Link.integral
#print axioms LengthGrowth.TwoEnds.Motion.Shape.Allowed.fixed
