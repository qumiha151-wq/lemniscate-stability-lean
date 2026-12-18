import SolitonClassification.Turning.Budget

/-! # Real harmonics and orthogonality -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

def co (n : ℤ) (t : ℝ) := cos (n*t)
def si (n : ℤ) (t : ℝ) := sin (n*t)

@[fun_prop] theorem co_c (n : ℤ) : Continuous (co n) := by unfold co; fun_prop
@[fun_prop] theorem si_c (n : ℤ) : Continuous (si n) := by unfold si; fun_prop

theorem co_p (n : ℤ) : Function.Periodic (co n) tau := by
  intro x
  unfold co tau
  rw [mul_add,cos_add_int_mul_two_pi]

theorem si_p (n : ℤ) : Function.Periodic (si n) tau := by
  intro x
  unfold si tau
  rw [mul_add,sin_add_int_mul_two_pi]

theorem co_d (n : ℤ) (t : ℝ) : HasDerivAt (co n) (-(n:ℝ)*si n t) t := by
  apply (((hasDerivAt_id' t).const_mul (n:ℝ)).cos).congr_deriv
  unfold si;ring

theorem si_d (n : ℤ) (t : ℝ) : HasDerivAt (si n) ((n:ℝ)*co n t) t := by
  apply (((hasDerivAt_id' t).const_mul (n:ℝ)).sin).congr_deriv
  unfold co;ring

theorem co_b (n : ℤ) (t : ℝ) : |co n t| ≤ 1 := abs_cos_le_one _
theorem si_b (n : ℤ) (t : ℝ) : |si n t| ≤ 1 := abs_sin_le_one _

theorem co_z (t : ℝ) : co 0 t = 1 := by simp [co]
theorem si_z (t : ℝ) : si 0 t = 0 := by simp [si]
theorem co_one (t : ℝ) : co 1 t = cos t := by simp [co]
theorem si_one (t : ℝ) : si 1 t = sin t := by simp [si]
theorem co_neg (n : ℤ) (t : ℝ) : co (-n) t = co n t := by simp [co]
theorem si_neg (n : ℤ) (t : ℝ) : si (-n) t = -si n t := by simp [si]

theorem co_prod (n m : ℤ) (t : ℝ) :
    co n t*co m t = (1/2)*(co (n-m) t+co (n+m) t) := by
  unfold co; rw [Int.cast_sub,Int.cast_add,sub_mul,add_mul,cos_sub,cos_add];ring

theorem si_prod (n m : ℤ) (t : ℝ) :
    si n t*si m t = (1/2)*(co (n-m) t-co (n+m) t) := by
  unfold co si; rw [Int.cast_sub,Int.cast_add,sub_mul,add_mul,cos_sub,cos_add];ring

theorem sc_prod (n m : ℤ) (t : ℝ) :
    si n t*co m t = (1/2)*(si (n-m) t+si (n+m) t) := by
  unfold co si; rw [Int.cast_sub,Int.cast_add,sub_mul,add_mul,sin_sub,sin_add];ring

theorem cs_prod (n m : ℤ) (t : ℝ) :
    co n t*si m t = (1/2)*(si (m-n) t+si (m+n) t) := by
  rw [mul_comm,sc_prod]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem av_co (n : ℤ) : av (co n) = if n=0 then 1 else 0 := by
  split_ifs with h
  · subst n
    exact (av_eq (co_z)).trans (av_c 1)
  have e := av_int (si_p n) (u:=fun t => (n:ℝ)*co n t) (si_d n) ((co_c n).const_mul _)
  rw [av_sm] at e
  exact (mul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr h)

theorem av_si (n : ℤ) : av (si n) = 0 := by
  by_cases h : n=0
  · subst n;exact (av_eq (si_z)).trans (av_c 0)
  have e := av_int (co_p n) (u:=fun t => -(n:ℝ)*si n t) (co_d n) ((si_c n).const_mul _)
  rw [av_sm] at e
  exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h))

theorem av_cc (n m : ℤ) :
    av (fun t => co n t*co m t) =
      (1/2)*((if n-m=0 then 1 else 0)+(if n+m=0 then 1 else 0)) := by
  rw [av_eq (co_prod n m),av_sm,av_add (co_c _) (co_c _),av_co,av_co]

theorem av_ss (n m : ℤ) :
    av (fun t => si n t*si m t) =
      (1/2)*((if n-m=0 then 1 else 0)-(if n+m=0 then 1 else 0)) := by
  rw [av_eq (si_prod n m),av_sm,av_sub (co_c _) (co_c _),av_co,av_co]

theorem av_sc (n m : ℤ) : av (fun t => si n t*co m t) = 0 := by
  rw [av_eq (sc_prod n m),av_sm,av_add (si_c _) (si_c _),av_si,av_si];ring

theorem av_cs' (n m : ℤ) : av (fun t => co n t*si m t) = 0 := by
  rw [av_eq (cs_prod n m),av_sm,av_add (si_c _) (si_c _),av_si,av_si];ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem av_left (a : ℝ) (f g : ℝ → ℝ) :
    av (fun t => a*f t*g t) = a*av (fun t => f t*g t) := by
  simp only [mul_assoc,av_sm]

theorem av_right (a : ℝ) (f g : ℝ → ℝ) :
    av (fun t => f t*(a*g t)) = a*av (fun t => f t*g t) := by
  simp only [mul_left_comm _ a,av_sm]

/-- Expand bilinear expressions under the mean. -/
macro "av_ring" : tactic => `(tactic| simp (disch := fun_prop) only [add_mul,mul_add,sub_mul,mul_sub,av_add,av_sub,av_left,av_right,
    av_sm,av_ms,av_neg,av_cc,av_ss,av_sc,av_cs',av_co,av_si,av_c])

def band (x a b : ℝ) (t : ℝ) := x*co 1 t+a*co 2 t+b*si 2 t

@[fun_prop] theorem band_c (x a b : ℝ) : Continuous (band x a b) := by
  unfold band;fun_prop

theorem band_r (x a b : ℝ) : rms (band x a b)^2 = (x^2+a^2+b^2)/2 := by
  rw [rsq];unfold band
  simp only [sq]
  av_ring
  norm_num
  ring

theorem band_av (x a b : ℝ) : av (band x a b) = 0 := by
  unfold band
  av_ring
  norm_num

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.co_prod
#print axioms ClosedSimilarity.Turning.si_prod
#print axioms ClosedSimilarity.Turning.sc_prod
#print axioms ClosedSimilarity.Turning.av_cc
#print axioms ClosedSimilarity.Turning.av_ss
#print axioms ClosedSimilarity.Turning.av_sc
#print axioms ClosedSimilarity.Turning.band_r
#print axioms ClosedSimilarity.Turning.band_av
