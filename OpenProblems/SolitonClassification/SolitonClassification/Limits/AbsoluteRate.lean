import SolitonClassification.Limits.AbsoluteMoment
import SolitonClassification.Limits.WeightedClock

/-! # An error uniform in the length for absolute curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem pi_cycle : π<cycle := by
  have u := gamma_lt_one
  rw [γ,div_lt_iff₀ (sq_pos_of_pos cycle_pos)] at u
  nlinarith [pi_pos,pi_lt_four,cycle_pos]

theorem abs_average : 0≤π/cycle ∧ π/cycle≤1 :=
  ⟨div_nonneg pi_pos.le cycle_pos.le,(div_le_one cycle_pos).mpr pi_cycle.le⟩

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem high_absolute {B : ℝ} (k : ∀ s, |deviation s|≤B)
    (s t : ℝ) (l : s<t) (h : ∀ x∈Icc s t, C*α^2≤z.w x) :
    increment (fun x => cumulative (fun y => |z.K y|) x-π/cycle*cumulative z.r x) s t
      (2*C*α*(t-s)+2*B*α^3+2*B*α^3) := by
  have u := a.pos
  obtain ⟨g,m⟩ := z.lift l (fun x i => (a.high (h x i)).1)
  refine corrected_increment (J:=fun _ => 2*B*α^3)
    (q:=fun x => 2*α^3*deviation (g x)) l.le ?_ ?_
  · intro x i
    obtain ⟨d,f,_⟩ := m x i
    have p := (a.high (h x i)).1
    have r := z.r_pos p
    refine ⟨(z.r x-2*α^3*z.clock x)*(|z.m x|-π/cycle),?_,?_⟩
    · apply (((cumulative_d z.K_c.abs x).sub
        ((cumulative_d z.r_c x).const_mul (π/cycle))).sub
        (((deviation_d (g x)).comp x d).const_mul (2*α^3))).congr_deriv
      rw [f,show |z.K x|=z.r x*|z.m x| by
        rw [Motion.m,abs_div,abs_of_pos r,mul_div_cancel₀ _ r.ne']]
      ring
    rw [abs_mul,abs_sub_comm]
    have b : abs (|z.m x|-π/cycle)≤1 :=
      abs_le.mpr ⟨by linarith [abs_average.2,abs_nonneg (z.m x)],
        by linarith [abs_average.1,z.m_bound p]⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) b).trans ((a.clock_bound (h x i)).trans
      (le_mul_of_one_le_left u.le (by linarith [a.large])))
  intro x _
  rw [abs_mul,abs_of_pos (by positivity : 0<2*α^3)]
  exact (mul_le_mul_of_nonneg_left (k _) (by positivity)).trans_eq (by ring)

theorem absolute_error {B : ℝ} (j : 1≤B) (k : ∀ s, |deviation s|≤B)
    (s t : ℝ) (l : s≤t) :
    |(∫ x in s..t, |z.K x|)-π/cycle*(∫ x in s..t, z.r x)|≤
      (2*C+8*B)*(α^3+α*(t-s)) := by
  have c := a.Cpos
  have e := a.pos
  have b : 0<B := zero_lt_one.trans_le j
  have y := sub_nonneg.mpr l
  let f (x : ℝ) := cumulative (fun y => |z.K y|) x-π/cycle*cumulative z.r x
  have m (u v : ℝ) (i : u≤v) (h : ∀ x∈Icc u v, z.w x≤2*(C*α^2)) :
      increment f u v (2*C*α*(v-u)+2*B*α^3) := by
    apply (increment_estimate _).mono i _ (le_add_of_nonneg_right (by positivity))
    apply derivative_increment i
    intro x hx
    refine ⟨_,(cumulative_d z.K_c.abs x).sub
      ((cumulative_d z.r_c x).const_mul (π/cycle)),?_⟩
    apply le_trans _ (a.low (h x hx))
    exact abs_le.mpr ⟨by linarith [abs_nonneg (z.K x),
      mul_le_of_le_one_left (z.r_nn x) abs_average.2],
      by linarith [z.K_bound x,mul_nonneg abs_average.1 (z.r_nn x)]⟩
  have r := (increment_estimate f).join
    (A:=2*C*α) (B:=2*B*α^3) (R:=6*B*α) (δ:=α^2)
    (J:=fun _ => 2*B*α^3) (η:=C*α^2)
    z.w_c (by positivity) (by positivity) (by positivity)
    (fun _ => by positivity) (by apply le_of_eq;ring)
    a.enter (fun _ _ => le_rfl) (a.high_absolute k) (fun u v i _ => m u v i) s t l
  simp only [increment,f] at r
  rw [show cumulative (fun u => |z.K u|) t-π/cycle*cumulative z.r t-
      (cumulative (fun u => |z.K u|) s-π/cycle*cumulative z.r s) =
      cumulative (fun u => |z.K u|) t-cumulative (fun u => |z.K u|) s-
      π/cycle*(cumulative z.r t-cumulative z.r s) by ring,
      cumulative_sub z.r_c,cumulative_sub z.K_c.abs] at r
  exact r.trans (by linarith [show 0≤B*α*(t-s) by positivity,show 0≤C*α^3 by positivity])

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.StressWindow.absolute_error
