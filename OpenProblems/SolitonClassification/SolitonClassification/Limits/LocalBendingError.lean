import SolitonClassification.Limits.WeightedClock

/-! # Local bending estimates with two stress-weighted boundary terms -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem weighted_bound {x B : ℝ} (h : C*α^2≤z.w x)
    (j : 1≤B) (k : ∀ s, |excess s|≤B) (s : ℝ) :
    |α^3*(z.m x*z.F x*(z.m x^2-γ)-z.v x*z.F x*excess s)/z.r x|≤(B+1)*C*α^2 := by
  obtain ⟨i,u⟩ := a.high h
  have p := a.pos
  have q : 0<B := zero_lt_one.trans_le j
  have c := a.Cpos
  have m : |z.m x^2-γ|≤1 := by
    have b := abs_le.mp (z.m_bound i)
    exact abs_le.mpr ⟨by linarith [gamma_lt_one,sq_nonneg (z.m x)],by nlinarith [γ_pos]⟩
  have f : |z.m x*z.F x*(z.m x^2-γ)|≤C := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*C*1 := by gcongr;exact z.m_bound i;exact a.force _
      _ = _ := by ring
  have g : |z.v x*z.F x*excess s|≤C*B := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*C*B := by gcongr;exact z.v_bound i;exact a.force _;exact k _
      _ = _ := by ring
  rw [abs_div,abs_of_pos (p.trans u),abs_mul,abs_of_pos (by positivity : 0<α^3),
    div_le_iff₀ (p.trans u)]
  calc
    _ ≤ α^3*(C+C*B) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add f g)) (by positivity)
    _ = (B+1)*C*α^2*α := by ring
    _ ≤ _ := by gcongr

theorem high_bending {B : ℝ} (j : 1≤B) (k : ∀ s, |excess s|≤B)
    (s t : ℝ) (l : s<t) (h : ∀ x∈Icc s t, C*α^2≤z.w x) :
    increment (fun x => z.primitive x-γ*cumulative z.w x) s t
      ((B+1)*C*α^2*(t-s)+B*α^3*z.r s+B*α^3*z.r t) := by
  obtain ⟨g,m⟩ := z.lift l (fun x i => (a.high (h x i)).1)
  refine corrected_increment (J:=fun x => B*α^3*z.r x)
    (q:=fun x => α^3*(z.r x*excess (g x))) l.le ?_ ?_
  · intro x i
    obtain ⟨d,f,_⟩ := m x i
    refine ⟨_,?_,a.weighted_bound (h x i) j k (g x)⟩
    apply (((z.primitive_d x).sub ((cumulative_d z.w_c x).const_mul γ)).sub
      (a.energy_identity (h x i) d f)).congr_deriv
    ring
  intro x i
  have u := a.pos
  have v := z.r_nn x
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<α^3),abs_of_nonneg v]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k _) v)
    (by positivity)).trans_eq (by ring)

theorem low_bending {B : ℝ} (j : 1≤B) (s t : ℝ) (l : s≤t)
    (h : ∀ x∈Icc s t, z.w x≤2*(C*α^2)) :
    increment (fun x => z.primitive x-γ*cumulative z.w x) s t
      ((B+1)*C*α^2*(t-s)+2*C*B*α^4) := by
  have c := a.Cpos
  have b : 0<B := zero_lt_one.trans_le j
  have m : 2*(C*α^2)≤(B+1)*C*α^2 := by
    rw [mul_assoc (B+1)];gcongr;linarith
  apply (increment_estimate _).mono l _ (le_add_of_nonneg_right (by positivity))
  apply derivative_increment l
  intro x i
  refine ⟨_,(z.primitive_d x).sub ((cumulative_d z.w_c x).const_mul γ),?_⟩
  have u : z.density x≤z.w x := (le_norm_self _).trans (z.density_le x)
  apply le_trans _ ((h x i).trans m)
  exact abs_le.mpr ⟨by linarith [z.density_nn x,mul_le_of_le_one_left (z.w_nn x) gamma_lt_one.le],
    by linarith [mul_nonneg γ_pos.le (z.w_nn x)]⟩

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.StressWindow.high_bending
#print axioms ClosedSimilarity.Limits.StressWindow.low_bending
