import SolitonClassification.NearMinimum.AngularSecants

/-! # Small equation errors improve the normalized maximum by a factor of two -/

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

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}


variable {A : ℝ}
namespace Data
variable (m : Data f g l d a b A B r C)
include m

theorem other (i : t∈Icc 0 r) :
    |g.k (l*t)|≤C*envelope r t ∧ |g.v (l*t)|≤C*envelope r t ∧
      |g.F (l*t)|≤C*envelope r t := by
  have h {x} (u : x^2≤g.size (l*t)) : |x|≤C*envelope r t := by
    rw [←Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt u).trans (m.other_cap _ i)
  refine ⟨h ?_,h ?_,h ?_⟩ <;> unfold Leg.size <;>
    linarith only [sq_nonneg (g.k (l*t)),sq_nonneg (g.v (l*t)),sq_nonneg (g.F (l*t))]

theorem terms (i : t∈Icc 0 r) (e : |speed l d| * C≤1/1000) :
    |speed l d*g.v (l*t)|≤envelope r t/1000 ∧
    |speed l d*(g.F (l*t)-g.k (l*t)^3/2)|≤2*envelope r t/1000 ∧
    |speed l d*g.G (l*t)*g.k (l*t)|≤2*envelope r t/1000 := by
  have h {x} (k : |x|≤C*envelope r t) : |speed l d*x|≤envelope r t/1000 := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left k (abs_nonneg (speed l d)),
      mul_le_mul_of_nonneg_right e (envelope_pos i).le]
  obtain ⟨x,y,z⟩ := m.other i
  obtain ⟨v,w⟩ := m.other_small _ i
  have j := h x
  refine ⟨h y,?_,?_⟩
  · have p : |g.k (l*t)^3/2|≤C*envelope r t := by
      rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ]
      have a := mul_le_of_le_one_left (abs_nonneg (g.k (l*t)))
        (pow_le_one₀ (abs_nonneg _) v (n:=2))
      linarith only [a,abs_nonneg (g.k (l*t)),x]
    rw [mul_sub]
    exact (abs_sub _ _).trans (by linarith only [h z,h p])
  rw [mul_right_comm,abs_mul]
  linarith only [mul_le_mul j w (abs_nonneg _) (div_nonneg (envelope_pos i).le (by norm_num))]

end Data
end Compare
end Passage

end

/-! ## Clock and cubic terms on a late radial interval -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}


variable {A : ℝ}
structure Tiny (f g : Leg) (l d a b A B r C : ℝ) : Prop extends Data f g l d a b A B r C where
  fast : |speed l d|≤1/1000
  product : |speed l d| * C≤1/1000
  spin : |(B-b)/d*scale r^2|≤1/1000
  other_spin : |B|≤1
  small : Small f r (1/1000)
  other : ∀ t∈Icc 0 r, |g.k (l*t)|≤1/1000 ∧ |g.v (l*t)|≤1 ∧ |g.F (l*t)|≤1

namespace Tiny
variable (m : Tiny f g l d a b A B r C)
include m

theorem clock (i : t∈Icc 0 r) :
    |diff l d t*g.k (l*t)|≤2*envelope r t/1000 ∧
    |diff l d t*g.v (l*t)|≤2*envelope r t/1000 ∧
    |diff l d t*(g.F (l*t)+B)|≤4*envelope r t/1000 := by
  obtain ⟨x,y,z⟩ := m.other _ i
  have h := diff_bound m.ratio i m.fast
  have e : |g.F (l*t)+B|≤2 := (abs_add_le _ _).trans (by linarith only [m.other_spin,z])
  simp only [abs_mul]
  have p {x : ℝ} (e : x≤1) := mul_le_of_le_one_right (abs_nonneg (diff l d t)) e
  refine ⟨(p (by linarith only [x] : |g.k (l*t)|≤1)).trans (by linarith only [h]),
    (p y).trans (by linarith only [h]),?_⟩
  linarith only [mul_le_mul_of_nonneg_left e (abs_nonneg (diff l d t)),h]

theorem cyclic (u : Late s) (j : t∈Icc s r) :
    |ν t*(gap f g l d).k t|≤envelope r t/1000 ∧
    |ν t*(gap f g l d).v t|≤envelope r t/1000 ∧
    |ν t*(gap f g l d).F t|≤envelope r t/1000 ∧
    |cubic (f.k t) (g.k (l*t))*(gap f g l d).k t|≤envelope r t/1000 ∧
    |(f.G t-1)*(gap f g l d).k t|≤2*envelope r t/1000 := by
  have i : t∈Icc 0 r := ⟨u.nn.trans j.1,j.2⟩
  obtain ⟨x,y,z⟩ := m.gap_bound.components i
  rw [one_mul] at x y z
  obtain ⟨a,_,_,b⟩ := m.small _ i
  have e : |f.G t-1|≤2/1000 := (abs_sub_le _ (axial t) _).trans
    (by linarith only [b,u.position t j.1])
  have h := cubic_le a (m.other _ i).1
  have c : |cubic (f.k t) (g.k (l*t))|≤1/1000 := by
    rw [abs_of_nonneg (cubic_nn _ _)]
    linarith only [h]
  have k : |ν t|≤1/1000 := by rw [abs_of_pos (positive i.1)];exact u.clock _ j.1
  have p {x y : ℝ} (v : |x|≤1/1000) (l : |y|≤envelope r t) :
      |x*y|≤envelope r t/1000 := by
    rw [abs_mul]
    linarith only [mul_le_mul v l (abs_nonneg _) (by norm_num)]
  refine ⟨p k x,p k y,p k z,p c x,?_⟩
  rw [abs_mul]
  linarith only [mul_le_mul e x (abs_nonneg _) (by norm_num)]

end Tiny
end Compare
end Passage

end

/-! ## A factor of two gain in the weighted secant bound -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}


variable {A : ℝ}
namespace Tiny
variable (m : Tiny f g l d a b A B r C)
include m

theorem residual (u : Late s) (v : ∀ t∈Icc s r, |(gap f g l d).G t| * C≤1/1000) :
    Forced (gap f g l d) (envelope r) s r (1/20) := by
  refine ⟨by norm_num,?_⟩
  intro t j
  have i : t∈Icc 0 r := ⟨u.nn.trans j.1,j.2⟩
  obtain ⟨x,y,z,h,k⟩ := m.cyclic u j
  obtain ⟨r₁,r₂,r₃⟩ := m.clock i
  obtain ⟨l₁,l₂,l₃⟩ := m.toData.terms i m.product
  have e := envelope_pos i
  let w := gap f g l d
  have p : |w.G t*g.k (l*t)|≤envelope r t/1000 := by
    rw [abs_mul]
    have b : |w.G t| * C≤1/1000 := v _ j
    linarith only [mul_le_mul_of_nonneg_right b e.le,
      mul_le_mul_of_nonneg_left (m.toData.other i).1 (abs_nonneg (w.G t))]
  have a : |ν t*((B-b)/d)|≤envelope r t/1000 := by
    rw [mul_comm]
    linarith only [rotation_le i ((B-b)/d),mul_le_mul_of_nonneg_right m.spin e.le]
  refine ⟨-ν t*w.k t/3+speed l d*g.v (l*t)-diff l d t*g.k (l*t)/3,
    -cubic (f.k t) (g.k (l*t))*w.k t-2*ν t*w.v t/3+
      speed l d*(g.F (l*t)-g.k (l*t)^3/2)-2*diff l d t*g.v (l*t)/3,
    (f.G t-1)*w.k t+w.G t*g.k (l*t)-ν t*(w.F t+(B-b)/d)+
      speed l d*g.G (l*t)*g.k (l*t)-diff l d t*(g.F (l*t)+B),
    (m.dk i.1).congr_deriv (by unfold w;ring),(m.dv i.1).congr_deriv (by unfold w;ring),
    (m.dF i.1).congr_deriv (by unfold w;ring),?_,?_,?_⟩
  · unfold w
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp x,abs_le.mp l₁,abs_le.mp r₁,e]
  · unfold w
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp y,abs_le.mp l₂,abs_le.mp r₂,e]
  unfold w at p ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp k,abs_le.mp p,abs_le.mp z,abs_le.mp a,
    abs_le.mp l₃,abs_le.mp r₃,e]

theorem squeeze (u : Late s) (j : s≤r) (v : ∀ t∈Icc s r, |(gap f g l d).G t| * C≤1/1000)
    (y : (gap f g l d).total r=0) (k : Capped (gap f g l d) (envelope r) 0 s (1/2)) :
    Capped (gap f g l d) (envelope r) 0 r (1/2) := by
  have a := k s (right_mem_Icc.mpr u.nn)
  have p := (envelope_pos (right_mem_Icc.mpr (u.nn.trans j))).le
  have h := m.residual u v
  have e : (gap f g l d).size s≤(10*(1/20)*envelope r s)^2 := by
    have l := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
    rw [Real.sq_sqrt (Leg.size_nn _ _)] at l
    rw [show (10:ℝ)*(1/20)=1/2 by norm_num]
    exact l
  intro t i
  rcases le_total t s with b|b
  · exact k t ⟨i.1,b⟩
  have x := h.energy (weight u.nn _) e
    (by rw [y,abs_zero];exact mul_nonneg (by norm_num) p) (show t∈Icc s r from ⟨b,i.2⟩)
  have d := Real.sqrt_le_sqrt x
  rw [show (10:ℝ)*(1/20)=1/2 by norm_num,Real.sqrt_sq
    (mul_nonneg (by norm_num) (envelope_pos i).le)] at d
  exact d

end Tiny
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Data.terms
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Tiny.clock
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Tiny.cyclic
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Tiny.residual
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Tiny.squeeze
