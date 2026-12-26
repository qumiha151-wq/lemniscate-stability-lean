import SolitonClassification.Remainders.OscillatorAxes

/-! # Endpoint and velocity errors in the two coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}
namespace Proxy
variable (m : Proxy d L X δ B F G) (h : Fitted d δ C L X) (bn : 0≤B)
include m h bn
theorem points (j : x∈Icc L X) :
    ‖fstAxis F G x-d.first x‖≤2*B/(x+δ) ∧
    ‖sndAxis F G x-d.second x‖≤4*B/(x+δ)^2 := by
  have a := (h.width j).1
  have c : B/(x+δ)≤3*B/(x+δ)^2 := by
    rw [div_le_div_iff₀ a (sq_pos_of_pos a)]
    linarith only [mul_le_mul_of_nonneg_right (h.width j).2 (mul_nonneg bn a.le)]
  constructor
  · rw [show fstAxis F G x-d.first x=
        (cos x:ℂ)*(F x-d.U x)-(sin x:ℂ)*(G x-d.V x) by unfold Face.first fstAxis;ring]
    apply (norm_sub_le ..).trans
    have k := (sin_short (h.range j).1 h.pos _).trans
      (mul_le_mul_of_nonneg_left (m.v x j) a.le)
    rw [show (x+δ)*(B/(x+δ)^2)=B/(x+δ) by field_simp] at k
    apply (add_le_add ((cos_bound ..).trans (m.u _ j)) k).trans_eq
    rw [←add_div,two_mul]
  rw [show sndAxis F G x-d.second x=
        (sin x:ℂ)*(F x-d.U x)+(cos x:ℂ)*(G x-d.V x) by unfold Face.second sndAxis;ring]
  apply (norm_add_le ..).trans
  apply (add_le_add ((sin_bound ..).trans ((m.u _ j).trans c))
    ((cos_bound ..).trans (m.v _ j))).trans_eq
  rw [←add_div]
  ring

omit bn in
theorem first_rate (j : x∈Icc L X) :
    ∃ Z, HasDerivAt (fstAxis F G) Z x ∧
      ‖Z-(sin x:ℂ)*(d.force x-d.U x)‖≤2*B/(x+δ)^2 := by
  obtain ⟨f,g,a,v,k,l⟩ := m.speed x j
  refine ⟨_,fst_d a v,?_⟩
  rw [sub_sub,←mul_add]
  have w := (h.width j).1
  have y := (sin_short (h.range j).1 h.pos _).trans (mul_le_mul_of_nonneg_left l w.le)
  rw [show (x+δ)*(B/(x+δ)^3)=B/(x+δ)^2 by field_simp] at y
  apply ((norm_sub_le ..).trans (add_le_add ((cos_bound ..).trans k) y)).trans_eq
  rw [←add_div,two_mul]

theorem second_rate (j : x∈Icc L X) :
    ∃ Z, HasDerivAt (sndAxis F G) Z x ∧ ‖Z‖≤C*δ+4*B/(x+δ)^3 := by
  obtain ⟨f,g,a,v,k,l⟩ := m.speed x j
  refine ⟨_,snd_d a v,?_⟩
  have w := (h.width j).1
  have c : B/(x+δ)^2≤3*B/(x+δ)^3 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos w) (pow_pos w 3)]
    linarith only [mul_le_mul_of_nonneg_right (h.width j).2 (mul_nonneg bn (sq_nonneg (x+δ)))]
  have y : ‖g+F x‖≤B/(x+δ)^3+C*δ := by
    apply le_trans _ (add_le_add l (h.error x))
    simpa only [add_sub_cancel_right] using
      (norm_sub_le (g+F x+(d.force x-d.U x)) (d.force x-d.U x))
  apply ((norm_add_le ..).trans (add_le_add ((sin_bound ..).trans (k.trans c))
    ((cos_bound ..).trans y))).trans_eq
  ring
end Proxy

end

/-! ## Endpoint and accumulated errors in the moving axes -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}
namespace Proxy
variable (m : Proxy d L X δ B F G) (h : Fitted d δ C L X) (bn : 0≤B)
include m h bn

theorem first_change (i : x∈Icc L X) (j : y∈Icc L X) :
    ‖d.first y-d.first x‖≤C*δ*|y-x|+3*(2*B/(L+δ)) := by
  have e (x : ℝ) (u : x∈Icc L X) : ‖fstAxis F G x-d.first x‖≤2*B/(x+δ)^1 := by
    rw [pow_one];exact (m.points h bn u).1
  have a (x : ℝ) (u : x∈Icc L X) :
      ∃ v, HasDerivAt (fstAxis F G) v x ∧ ‖v‖≤C*δ+2*B/(x+δ)^(1+1) := by
    obtain ⟨v,dv,k⟩ := m.first_rate h u
    have r := (sin_bound x _).trans (h.error x)
    refine ⟨v,dv,?_⟩
    rw [add_comm]
    apply le_trans _ (add_le_add k r)
    simpa only [sub_add_cancel] using (norm_add_le (v-(sin x:ℂ)*(d.force x-d.U x))
      ((sin x:ℂ)*(d.force x-d.U x)))
  simpa only [pow_one] using decay_control h.pos h.left le_rfl (by positivity) e a i j

theorem second_change (i : x∈Icc L X) (j : y∈Icc L X) :
    ‖d.second y-d.second x‖≤C*δ*|y-x|+3*(4*B/(L+δ)^2) :=
  decay_control h.pos h.left (by decide : 1≤2) (by positivity)
    (fun _ v => (m.points h bn v).2) (fun _ v => m.second_rate h bn v) i j
end Proxy

end

/-! ## Uniform estimates and the short interval next to a peak -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}
namespace Fitted
variable (h : Fitted d δ C L X)
include h

theorem length (i : x∈Icc L X) (j : y∈Icc L X) : |y-x|≤2 := by
  rw [abs_le]
  constructor <;> linarith only [(h.range i).1,(h.range i).2,(h.range j).1,(h.range j).2,pi_lt_four]

theorem change (i : x∈Icc L X) (j : y∈Icc L X) :
    ‖d.first y-d.first x‖≤C*δ*|y-x|+49152*C*δ^2 ∧
    ‖d.second y-d.second x‖≤C*δ*|y-x|+3*(4*(8192*C*δ^3)/(L+δ)^2) := by
  obtain ⟨F,G,m⟩ := h.proxy
  have v := h.pos
  have a := h.cp
  have l := h.left
  have r : 0≤8192*C*δ^3 := by positivity
  refine ⟨(m.first_change h r i j).trans (add_le_add le_rfl ?_),m.second_change h r i j⟩
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [show 0≤C*δ^2*L by positivity]

theorem coarse_frame (i : x∈Icc L X) (j : y∈Icc L X) :
    ‖d.first y-d.first x‖≤50000*C*δ ∧ ‖d.second y-d.second x‖≤100000*C*δ := by
  have b := mul_le_mul_of_nonneg_left (h.length i j) (mul_pos h.cp h.pos).le
  have c := h.cp
  have e := h.pos
  have l := h.left
  have w := mul_pos c e
  have u : 3*(4*(8192*C*δ^3)/(L+δ)^2)≤98304*C*δ := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le
      (show δ≤L+δ by linarith only [l]) 2) w.le]
  obtain ⟨p,q⟩ := h.change i j
  exact ⟨by linarith only [p,b,w,mul_le_mul_of_nonneg_left h.small w.le],
    by linarith only [q,b,u,w]⟩

theorem peak_frame (i : 1≤L) (u : x∈Icc L X) (v : y∈Icc L X)
    (a : |y-x|≤δ) :
    ‖d.first y-d.first x‖≤50000*C*δ^2 ∧ ‖d.second y-d.second x‖≤100000*C*δ^2 := by
  have b := mul_le_mul_of_nonneg_left a (mul_pos h.cp h.pos).le
  have c := h.cp
  have e := h.pos
  have w := mul_pos c (sq_pos_of_pos e)
  have r : 3*(4*(8192*C*δ^3)/(L+δ)^2)≤98304*C*δ^2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have y : δ≤(L+δ)^2 := by nlinarith only [i,e,h.small]
    linarith only [mul_le_mul_of_nonneg_left y w.le]
  obtain ⟨p,q⟩ := h.change u v
  exact ⟨by linarith only [p,b,w],by linarith only [q,b,r,w]⟩
end Fitted

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Proxy.points
#print axioms ClosedSimilarity.Limits.Remainders.Proxy.first_rate
#print axioms ClosedSimilarity.Limits.Remainders.Proxy.second_rate
#print axioms ClosedSimilarity.Limits.Remainders.Proxy.first_change
#print axioms ClosedSimilarity.Limits.Remainders.Proxy.second_change
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.change
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.coarse_frame
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.peak_frame
