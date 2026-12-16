import CentroidEscape.WeightedField
import Mathlib.Topology.Order.Compact

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Chord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d M : ℝ} {f : ℝ → E}

/-- A quadratic midpoint defect controls the error on the full chord.
    A positive maximum and a single reflection about the maximizing
    parameter suffice. -/
theorem inside (hd : 0 < d) (hc : ContinuousOn f (Icc 0 d))
    (mid : ∀ a ∈ Icc 0 d, ∀ b ∈ Icc 0 d,
      ‖f ((a+b)/2)-(1/2:ℝ) • (f a+f b)‖ ≤ M*(a-b)^2)
    {s : ℝ} (hs : s ∈ Icc 0 d) :
    ‖f s-f 0-(s/d) • (f d-f 0)‖ ≤ 4*M*s*(d-s) := by
  let e := fun t : ℝ => f t-f 0-(t/d) • (f d-f 0)
  let g := fun t : ℝ => ‖e t‖ - 4*M*t*(d-t)
  have cv : ContinuousOn g (Icc 0 d) := by
    have v : ContinuousOn e (Icc 0 d) :=
      (hc.sub continuousOn_const).sub ((continuousOn_id.div_const d).smul continuousOn_const)
    exact v.norm.sub (by fun_prop)
  have avg (a : ℝ) (ha : a ∈ Icc 0 d) (b : ℝ) (hb : b ∈ Icc 0 d) :
      2*g ((a+b)/2) ≤ g a+g b := by
    have h : ‖e ((a+b)/2)-(1/2:ℝ) • (e a+e b)‖ ≤ M*(a-b)^2 := by
      convert mid a ha b hb using 2
      unfold e
      module
    have t := norm_sub_le_norm_sub_add_norm_sub (e ((a+b)/2)) ((1/2:ℝ) • (e a+e b)) 0
    rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at t
    unfold g
    linarith only [t,h,norm_add_le (e a) (e b)]
  have m : g 0=0 := by simp [g,e]
  have n : g d=0 := by simp [g,e,div_self hd.ne']
  obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ cv
  have upper (t : ℝ) (h : t ∈ Icc 0 d) : g t ≤ g x := mx h
  have k : g x ≤ 0 := by
    rcases le_total (2*x) d with h|h
    · have mem : 2*x ∈ Icc 0 d := ⟨by linarith only [hx.1],h⟩
      have a := avg 0 (left_mem_Icc.mpr hd.le) (2*x) mem
      rw [show (0+2*x)/2=x by ring,m] at a
      linarith only [a,upper _ mem]
    · have mem : 2*x-d ∈ Icc 0 d := ⟨by linarith only [h],by linarith only [hx.2]⟩
      have a := avg d (right_mem_Icc.mpr hd.le) (2*x-d) mem
      rw [show (d+(2*x-d))/2=x by ring,n] at a
      linarith only [a,upper _ mem]
  exact sub_nonpos.mp ((upper s hs).trans k)

theorem slope (hd : 0 < d) (hM : 0 ≤ M) (hc : ContinuousOn f (Icc 0 d))
    (mid : ∀ a ∈ Icc 0 d, ∀ b ∈ Icc 0 d,
      ‖f ((a+b)/2)-(1/2:ℝ) • (f a+f b)‖ ≤ M*(a-b)^2)
    {L s : ℝ} (endpoints : ‖f d-f 0‖ ≤ L*d) (hs : s ∈ Icc 0 d) :
    ‖f s-f 0‖ ≤ (L+4*M*d)*s := by
  have a := inside hd hc mid hs
  have v := norm_sub_le_norm_sub_add_norm_sub (f s-f 0) ((s/d) • (f d-f 0)) 0
  rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs.1 hd.le)] at v
  have k := mul_le_mul_of_nonneg_left endpoints (div_nonneg hs.1 hd.le)
  rw [show s/d*(L*d)=L*s by field_simp] at k
  linarith only [a,v,k,mul_nonneg hM (sq_nonneg s)]

end Chord

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Chord.inside
#print axioms CentroidEscape.Short.Chord.slope
