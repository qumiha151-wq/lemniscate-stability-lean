import LengthGrowth.ActualFlow.GapFormula

/-! One set of constants for the three local coefficients and the
nonlocal kernel of the actual front, including dependence on b. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open Real

variable {a : Profile}

theorem row_regular (h : Matching.Front a) (j : ℕ) :
    ContDiff ℝ 1 (row a j) ∧ Decays (row a j) := by
  have hk := contDiff_infty.mp a.smooth.1 1
  have hp := contDiff_infty.mp a.smooth.2.1 1
  have hf := contDiff_infty.mp a.smooth.2.2.1 1
  have hg := contDiff_infty.mp a.smooth.2.2.2 1
  have hh := h.localized
  unfold row
  by_cases j0 : j = 0
  · refine ⟨?_,by simpa only [j0,if_true] using hh.zeroth⟩
    simp [j0,c₀,profileState]
    fun_prop
  by_cases j1 : j = 1
  · refine ⟨?_,by simpa only [j1,if_true,if_false,one_ne_zero] using hh.first⟩
    simp [j1,c₁,profileState]
    fun_prop
  · refine ⟨?_,by simpa only [j0,j1,if_false] using hh.second⟩
    simp [j0,j1,c₂,profileState]
    fun_prop

def nearScale (L b : ℝ) := |b| + exp (-(1/128)*L)

theorem nearScale_pos (L b : ℝ) : 0 < nearScale L b := by unfold nearScale; positivity

structure LocalControl (a : Profile) (C : ℝ) : Prop where
  pos : 0 < C
  cut : ∀ {L b x : ℝ}, 1 ≤ L → |b| ≤ 1/2 → x ∈ Icc 0 L → ∀ j : ℕ, j ≤ 2 →
    |scaledRow a L b x j - core L x * row a j x| ≤ C * nearScale L b * exp (-(1/16)*x)
  kernel : ∀ {L b x y : ℝ}, 1 ≤ L → |b| ≤ 1/2 → x ∈ Icc 0 L → y ∈ Icc 0 x →
    |dilatedKernel a L b x y - core L x * smoothKernel a x y| ≤ C * nearScale L b * exp (-(1/16)*x)
  lip : ∀ {L b c x : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 → x ∈ Icc 0 L →
    ∀ j : ℕ, j ≤ 2 →
      |scaledRow a L b x j - scaledRow a L c x j| ≤ C * |b-c| * exp (-(1/16)*x)
  kernelLip : ∀ {L b c x y : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
    x ∈ Icc 0 L → y ∈ Icc 0 x →
    |dilatedKernel a L b x y - dilatedKernel a L c x y| ≤ C * |b-c| * exp (-(1/16)*x)

theorem local_control (h : Matching.Front a) : ∃ C, LocalControl a C := by
  choose M hm hc hl using fun j => scale_coeff (row_regular h j).1 (row_regular h j).2
  obtain ⟨K,hK,hc',hl'⟩ := scale_kernel h
  obtain ⟨N,hN⟩ := ((finite_Iic (2:ℕ)).image M).bddAbove
  let C := max N K
  have hk : K ≤ C := le_max_right _ _
  have hj (j : ℕ) (hj : j ≤ 2) : M j ≤ C :=
    (hN ⟨j,hj,rfl⟩).trans (le_max_left _ _)
  have up {s z : ℝ} (x : ℝ) (hs : s ≤ C) (hz : 0 ≤ z) :
      s*z*exp (-(1/16)*x) ≤ C*z*exp (-(1/16)*x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hz) (exp_pos _).le
  refine ⟨C,hK.trans_le hk,?_,?_,?_,?_⟩
  · intro L b x hL hb hx j he
    exact (hc j hL hb hx j (by omega)).trans (up x (hj j he) (nearScale_pos L b).le)
  · intro L b x y hL hb hx hy
    exact (hc' hL hb hx hy).trans (up x hk (nearScale_pos L b).le)
  · intro L b c x hL hb hd hx j he
    exact (hl j hL hb hd hx j (by omega)).trans (up x (hj j he) (abs_nonneg _))
  · intro L b c x y hL hb hd hx hy
    exact (hl' hL hb hd hx hy).trans (up x hk (abs_nonneg _))


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.local_control
