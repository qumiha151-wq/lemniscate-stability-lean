import SolitonClassification.Limits.LoadScale

/-! # A quantitative contact test in the original arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem scaled_band {q : Parameters} {x ε μ r c y : ℝ}
    (a : LoadScale q ε μ r c) (h : p.loadAt x = r)
    (l : |y-x/c|≤8*q.T*(μ*r/c)) :
    |c*y-x|≤ε*r ∧ 1/2 ≤ (p.orbit.rescale c a.pos).R y ∧
      (p.orbit.rescale c a.pos).R y ≤ 1 := by
  have m : |c*y-x| ≤ 8*q.T*μ*r := by
    have g := mul_le_mul_of_nonneg_left l a.pos.le
    rw [←show |c*(y-x/c)|=c*|y-x/c| by rw [abs_mul,abs_of_pos a.pos],mul_sub,
      mul_div_cancel₀ _ a.pos.ne'] at g
    exact g.trans_eq (by field_simp [a.pos.ne'])
  have v := (p.load_lip (c*y) x).trans (mul_le_mul_of_nonneg_left m
    (zero_le_one.trans scale_large))
  rw [h] at v
  have j : |p.loadAt (c*y)-r| ≤ 1/20*r := by
    linarith [mul_le_mul_of_nonneg_right a.flat a.far.le]
  have b := abs_le.mp j
  have k := mul_le_mul_of_nonneg_left b.1 (pow_pos a.pos 3).le
  have t := mul_le_mul_of_nonneg_left b.2 (pow_pos a.pos 3).le
  have g : 3/4 ≤ c^3*p.loadAt (c*y) := by linarith [a.normal]
  have f : c^3*p.loadAt (c*y) ≤ 1 := by linarith [a.normal]
  rw [scaled_load,load_eq,show c^6*p.loadAt (c*y)^2=(c^3*p.loadAt (c*y))^2 by ring]
  exact ⟨m.trans (mul_le_mul_of_nonneg_right a.near a.far.le),by nlinarith,by nlinarith⟩

theorem contact_test {q : Parameters} {x ε μ r c : ℝ}
    (a : LoadScale q ε μ r c) (h : p.loadAt x = r)
    (cap : ∀ y, |y-x|≤ε*r → stress p.c y≤μ*r^2) :
    c^3*|p.c.force x| < q.θ := by
  have l : |p.b| ≤ scaleBound := by
    unfold scaleBound
    linarith [p.pitch,p.a_le]
  have b : |c^4*p.b| ≤ q.d := by
    rw [abs_mul,abs_of_pos (pow_pos a.pos 4)]
    exact (mul_le_mul_of_nonneg_left l (pow_pos a.pos 4).le).trans a.small
  have i : c^4*p.a*(μ*r/c) ≤ q.d := (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (pow_pos a.pos 4).le p.a_le)
    (zero_le_one.trans a.one)).trans a.speed
  have g := local_contact (x:=x/c) (z:=p.orbit.rescale c a.pos) q a.one
    (mul_pos (pow_pos a.pos 4) p.ap).le i b
  have t : |(p.orbit.rescale c a.pos).F (x/c)|<q.θ := by
    apply g
    intro y hy
    obtain ⟨u,v,w⟩ := p.scaled_band a h hy
    refine ⟨v,w,?_⟩
    rw [scaled_size]
    apply (mul_le_mul_of_nonneg_left (cap (c*y) u) (sq_nonneg c)).trans
    rw [le_div_iff₀ a.pos]
    linarith [mul_le_mul_of_nonneg_right (show c^3*r≤1 by linarith [a.normal])
      (mul_pos a.width a.far).le]
  change |c^3*p.orbit.F (c*(x/c))| < q.θ at t
  rw [mul_div_cancel₀ _ a.pos.ne',p.orbit_force,abs_mul,abs_of_pos (pow_pos a.pos 3)] at t
  exact t

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.scaled_band
#print axioms ClosedSimilarity.Limits.Profile.contact_test
