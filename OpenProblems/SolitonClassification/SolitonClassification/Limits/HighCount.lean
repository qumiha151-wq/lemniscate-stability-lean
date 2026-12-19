import SolitonClassification.Limits.RootMeasure
import SolitonClassification.Limits.HalfWave
import SolitonClassification.Limits.WeightedClock

/-! # A stress-dependent clock and its half-open inflection count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem high_count {Z : Set ℝ} (r : RootChoice z Z) (s t : ℝ)
    (l : s<t) (h : ∀ x∈Icc s t, C*α^2≤z.w x) :
    countError Z α (fun x => cumulative z.r x/cycle) s t
      (α/cycle*(t-s)+α^3) := by
  obtain ⟨g,m⟩ := z.lift l (fun x i => (a.high (h x i)).1)
  have u := a.pos
  have j := cycle_pos
  have v : 0<cycle/2 := by positivity
  let f (x : ℝ) := g x/(cycle/2)
  have d (x : ℝ) (i : x∈Icc s t) : HasDerivAt f (z.clock x/(cycle/2)) x :=
    (m x i).1.div_const _
  have c : ContinuousOn f (Icc s t) := fun x i => (d x i).continuousAt.continuousWithinAt
  have b : StrictMonoOn f (Icc s t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c ?_
    intro x i
    have k := interior_subset i
    rw [(d x k).deriv]
    exact div_pos (a.clock_positive (h x k)) v
  have e (x : ℝ) (i : x∈Icc s t) : x∈Z ↔ ∃ n : ℤ, f x=n := by
    have w := (a.high (h x i)).1
    have y : z.K x=0 ↔ M (g x)=0 := by
      rw [(m x i).2.1,Motion.m,div_eq_zero_iff,or_iff_left (z.r_pos w).ne']
    simp only [r.strong w,y,M_zero_iff,f,div_eq_iff v.ne']
  obtain ⟨n,k⟩ := count_lattice l.le c b e
  refine ⟨n,?_⟩
  have p : increment (fun x => α^3*f x-cumulative z.r x/cycle) s t
      (α/cycle*(t-s)) := by
    apply derivative_increment l.le
    intro x i
    refine ⟨(2*α^3*z.clock x-z.r x)/cycle,?_,?_⟩
    · apply (((d x i).const_mul (α^3)).sub ((cumulative_d z.r_c x).div_const cycle)).congr_deriv
      ring
    rw [abs_div,abs_of_pos j]
    exact div_le_div_of_nonneg_right (a.clock_bound (h x i)) j.le
  have y := mul_le_mul_of_nonneg_left k (show 0≤α^3 by positivity)
  rw [←abs_of_nonneg (show 0≤α^3 by positivity),←abs_mul,abs_of_nonneg
    (show 0≤α^3 by positivity),mul_one] at y
  simp only [increment,abs_le] at p y ⊢
  constructor <;> linarith

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.StressWindow.high_count
