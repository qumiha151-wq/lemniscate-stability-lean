import SolitonClassification.NearMinimum.AxialDifference

/-! # Axial control through the full interval and decay in its expanding interior -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

variable {z : ℝ → ℝ}
namespace Damped
variable (m : Damped z r B C)

def factor (t : ℝ) := scale t^3

theorem factor_pos (j : 0≤t) : 0<factor t := pow_pos (scale_pos j) _

theorem factor_d (j : 0≤t) : HasDerivAt factor (factor t*ν t) t := by
  apply ((ds j).pow 3).congr_deriv
  unfold factor;ring

theorem factor_mono (i : 0≤s) (j : s≤t) : factor s≤factor t := by
  have a := length_le i j
  unfold length at a
  exact (sub_le_sub_iff_right _).mp a

theorem high : Tendsto factor atTop atTop :=
  (tendsto_pow_atTop (by decide : 3≠0)).comp scale_top

include m

theorem signed (j : 0≤s) (k : t≤r) (u : s≤t) (a : |e|=1) :
    factor t*(e*z t-B)-factor s*(e*z s-B)≤
      2000*(factor t*C)*(χ s+χ (r-t)) := by
  apply signed_cost (z:=fun x => factor x*(e*z x-B)) j k u
    (mul_nonneg (factor_pos (j.trans u)).le m.size)
  intro x i
  have g : x∈Icc 0 r := ⟨j.trans i.1,i.2.trans k⟩
  obtain ⟨v,h,d⟩ := m.ode x g
  have q : e*(v+ν x*z x)≤B*ν x+C*envelope r x := by
    apply (le_abs_self _).trans
    rw [abs_mul,a,one_mul]
    exact d
  refine ⟨_,(factor_d g.1).mul ((h.const_mul e).sub_const B),?_⟩
  have l := mul_le_mul_of_nonneg_left q (factor_pos g.1).le
  have b := mul_le_mul_of_nonneg_right (factor_mono g.1 i.2)
    (mul_nonneg m.size (envelope_pos g).le)
  linarith only [l,b]

theorem estimate (j : 0≤s) (k : t≤r) (u : s≤t) :
    |z t|≤B+factor s*|z s|/factor t+2000*C*(χ s+χ (r-t)) := by
  have h (e : ℝ) (a : |e|=1) :
      e*z t≤B+factor s*|z s|/factor t+2000*C*(χ s+χ (r-t)) := by
    have x : e*z s≤|z s| := (le_abs_self _).trans_eq (by rw [abs_mul,a,one_mul])
    have g := factor_pos (j.trans u)
    rw [←sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ g]
    linarith only [m.signed j k u a,mul_le_mul_of_nonneg_left x (factor_pos j).le,
      mul_nonneg (factor_pos j).le m.bias]
  rw [abs_le]
  constructor <;> linarith only [h 1 (by norm_num),h (-1) (by norm_num)]

end Damped
end Compare
end Passage

end

/-! ## A uniform central strip estimate for an arbitrary damped sequence -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

variable {z : ℝ → ℝ}
namespace Damped
variable (m : Damped z r B C)

theorem bounded (m : Damped z r B C) (a : z 0=0) (j : t∈Icc 0 r) :
    |z t|≤B+4000*C := by
  have k := m.estimate le_rfl j.2 j.1
  rw [a,abs_zero,mul_zero,zero_div,add_zero,χ_zero] at k
  linarith only [k,mul_le_mul_of_nonneg_left
    (χ_bound (sub_nonneg.mpr j.2)) m.size]

theorem strip (p : 0<ε) :
    ∃ M>0, ∀ {r B : ℝ} {z : ℝ → ℝ}, Damped z r B C → z 0=0 →
      B≤1 → B<ε/4 → ∀ t, M≤t → M≤r-t → |z t|<ε := by
  have a := χ_limit.const_mul (2000*C)
  rw [mul_zero] at a
  have e : 0<ε/4 := by positivity
  obtain ⟨s,h,k⟩ := ((eventually_gt_atTop (0:ℝ)).and (a.eventually_lt_const e)).exists
  have b := high.const_div_atTop (factor s*(1+4000*C))
  obtain ⟨M,g⟩ := ((eventually_ge_atTop s).and
    ((a.eventually_lt_const e).and (b.eventually_lt_const e))).exists_forall_of_atTop
  refine ⟨M,h.trans_le (g M le_rfl).1,?_⟩
  intro r B z m i j l t u v
  have st := (g t u).1
  have tr : t≤r := sub_nonneg.mp (h.le.trans (g _ v).1)
  have d := m.bounded i (show s∈Icc 0 r from ⟨h.le,st.trans tr⟩)
  have f := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (d.trans (add_le_add_left j _)) (factor_pos h.le).le) (factor_pos (h.le.trans st)).le
  linarith only [m.estimate h.le tr st,l,k,(g _ v).2.1,f,(g _ u).2.2]

end Damped
end Compare
end Passage

end

/-! ## The axial gap is bounded and vanishes in every expanding interior -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem axial_bound :
    ∃ C>0, ∀ᶠ n in atTop, ∀ t∈Icc 0 (w.duration n), |(jump d w z n).G t|≤C := by
  obtain ⟨H,a,b,k,h⟩ := p.damped
  refine ⟨1+4000*H,by positivity,?_⟩
  filter_upwards [p.exact,h,k.eventually_lt_const zero_lt_one] with n e m j t i
  exact (m.bounded e.2.2 i).trans (add_le_add_left j.le _)

theorem interior (a : 0<ε) :
    ∃ M>0, ∀ᶠ n in atTop, ∀ x, M≤x → M≤w.duration n-x → |(jump d w z n).G x|<ε := by
  obtain ⟨H,_,b,k,h⟩ := p.damped
  obtain ⟨M,g,i⟩ := Damped.strip (C:=H) a
  refine ⟨M,g,?_⟩
  filter_upwards [p.exact,h,k.eventually_lt_const zero_lt_one,
    k.eventually_lt_const (show 0<ε/4 by positivity)] with n e m j l
  exact i m e.2.2 j.le l

theorem axial_zero (a : Tendsto t atTop atTop)
    (b : Tendsto (fun n => w.duration n-t n) atTop atTop) :
    Tendsto (fun n => (jump d w z n).G (t n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  obtain ⟨M,_,u⟩ := p.interior h
  filter_upwards [u,a.eventually (eventually_ge_atTop M),
    b.eventually (eventually_ge_atTop M)] with n k i j
  rw [Real.dist_eq,sub_zero]
  exact k _ i j

end Aligned
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Damped.estimate
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Damped.strip
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.axial_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.interior
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.axial_zero
