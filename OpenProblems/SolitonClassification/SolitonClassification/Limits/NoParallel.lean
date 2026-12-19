import SolitonClassification.Limits.UnmarkedClock

/-! # The stress cannot return to its initial direction before half a revolution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem companion_axis {W : ℝ → ℂ} {x : ℝ} (h : 0<‖W x‖) :
    companion W x=(↑(3*omega0*radius W x):ℂ)*axis W x := by
  have i := Complex.ofReal_ne_zero.mpr (radius_pos h).ne'
  rw [companion,axis,momentum,←radius_sq]
  push_cast
  field_simp

def probe (δ : ℝ) := √δ/omega0
theorem probe_pos {δ : ℝ} (d : 0<δ) : 0<probe δ := div_pos (Real.sqrt_pos.mpr d) omega0_pos

namespace Convergence
variable {z : ℕ → Motion} {Y W : ℝ → ℂ} {x : ℝ} (a : Convergence z Y W)
include a


theorem independent {δ : ℝ} (d : 0<δ) (h : ∀ x, δ≤‖W x‖)
    (k : ∀ x, ‖W x‖≤1) (r : ℝ) : Y 0≠(r:ℂ)*companion W 0 := by
  have m (x : ℝ) := d.trans_le (h x)
  have j := omega0_pos
  have v := (a.angle_range d h k (div_nonneg pi_pos.le j.le)).1
  rw [mul_div_cancel₀ _ j.ne'] at v
  have c : Continuous (angleFrom W 0) :=
    continuous_iff_continuousAt.mpr fun x => (a.clock_global m x).continuousAt
  obtain ⟨u,e⟩ := intermediate_value_univ 0 (π/omega0) c
    (show π∈Icc _ _ from ⟨by rw [angle_self];exact pi_pos.le,v⟩)
  let f (t : ℝ) := cos (angleFrom W 0 t)-r*sin (angleFrom W 0 t)
  have g : Continuous f := (continuous_cos.comp c).sub (continuous_const.mul (continuous_sin.comp c))
  obtain ⟨t,b⟩ := intermediate_value_univ u 0 g (show (0:ℝ)∈Icc _ _ by
    simp [f,e,angle_self])
  intro i
  have u := a.unmarked_formula m t
  have y : companion W t=0 := by
    rw [u,i]
    have q : cos (angleFrom W 0 t)=r*sin (angleFrom W 0 t) := sub_eq_zero.mp b
    rw [q,Complex.ofReal_mul]
    ring
  have p := radius_pos (m t)
  have z := companion_norm W t
  rw [y,norm_zero] at z
  exact (show 0<3*omega0*radius W t by positivity).ne z

theorem fresh_direction {δ : ℝ} (d : 0<δ) (h : ∀ x, δ≤‖W x‖)
    (k : ∀ x, ‖W x‖≤1) : axis W (probe δ)≠axis W 0 := by
  let t := probe δ
  let b := angleFrom W 0 t
  have m (x : ℝ) := d.trans_le (h x)
  have j := omega0_pos
  have g := probe_pos d
  obtain ⟨l,u⟩ := a.angle_range d h k g.le
  have q : 0<sin b := sin_pos_of_pos_of_lt_pi ((mul_pos j g).trans_le l)
    (u.trans_lt (by rw [probe,div_mul_div_cancel₀ (Real.sqrt_pos.mpr d).ne',
      div_self j.ne'];linarith [pi_gt_three]))
  have r := radius_pos (m 0)
  let v := radius W t/radius W 0
  intro i
  have e : companion W t=(v:ℂ)*companion W 0 := by
    rw [companion_axis (m t),companion_axis (m 0),show axis W t=axis W 0 from i]
    unfold v
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr r.ne']
  have f : companion W 0*(cos b:ℂ)-Y 0*(sin b:ℂ)=(v:ℂ)*companion W 0 :=
    (a.unmarked_formula m t).symm.trans e
  apply a.independent d h k ((cos b-v)/sin b)
  rw [Complex.ofReal_div,Complex.ofReal_sub,div_mul_eq_mul_div,
    eq_div_iff (Complex.ofReal_ne_zero.mpr q.ne')]
  linear_combination -f

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.independent
#print axioms ClosedSimilarity.Limits.Convergence.fresh_direction
