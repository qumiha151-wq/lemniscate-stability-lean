import LengthGrowth.ActualFlow.ShortBarrier

noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

def energy (x : V4) : ℝ := x 0^2+x 1^2+x 2^2+x 3^2
def product4 (x v : V4) : ℝ := x 0*v 0+x 1*v 1+x 2*v 2+x 3*v 3

theorem energy_nonneg (x : V4) : 0 ≤ energy x := by unfold energy; positivity

theorem energy_cont : Continuous energy := by unfold energy; fun_prop

/-- The Euclidean norm on the four nonconstant coordinates. -/
def early : Control where
  rho x := √(energy x)
  C := 2
  lower x := by
    apply le4 <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;>
      unfold energy <;>
      linarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
  upper x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h (i : Fin 4) : x i ^ 2 ≤ ‖x‖^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (coord4 x i) 2
    unfold energy
    linarith only [h 0,h 1,h 2,h 3]
  cont := energy_cont.sqrt
  nonneg := by norm_num

theorem early_sq (x : V4) : early.rho x ^ 2 = energy x :=
  Real.sq_sqrt (energy_nonneg x)

private theorem sum4 (x : V4) :
    |x 0|+|x 1|+|x 2|+|x 3| ≤ 2*early.rho x := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (early.positive _))
  rw [mul_pow,early_sq]
  have eq (a b c d : ℝ) :
      (a+b+c+d)^2 ≤ 2^2*(a^2+b^2+c^2+d^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  simpa only [sq_abs,energy] using eq |x 0| |x 1| |x 2| |x 3|

private theorem forcing (x v : V4) {r : ℝ} (hr : ‖v‖ ≤ r) :
    product4 x v ≤ 2*early.rho x*r := by
  have q (i : Fin 4) : x i*v i ≤ |x i| *r := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((coord4 v i).trans hr) (abs_nonneg _)
  unfold product4
  linarith only [q 0,q 1,q 2,q 3,
    mul_le_mul_of_nonneg_right (sum4 x) ((norm_nonneg _).trans hr)]

def EarlyRows (y : State) (μ : ℝ) : Prop :=
  |1-3/2*(y 0)^2|+|y 2|+|y 3| ≤ 2*μ ∧
  1+|1-3/2*(y 0)^2| ≤ 2*μ ∧ 1+|y 3| ≤ 2*μ

private theorem cross_term (k a b : ℝ) :
    2*k*a*b ≤ |k| *(a^2+b^2) := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_mul,show |(2:ℝ)| = 2 by norm_num]
  have h := sq_nonneg (|a|-|b|)
  rw [sub_sq,sq_abs,sq_abs] at h
  linarith only [mul_le_mul_of_nonneg_left
    (show 2*|a| *|b| ≤ a^2+b^2 by linarith only [h]) (abs_nonneg k)]

theorem early_quadratic {y : State} {μ : ℝ} (h : EarlyRows y μ) (x : V4) :
    product4 x (lin y x) ≤ μ*energy x := by
  obtain ⟨k,p,f⟩ := h
  have g : |y 2| ≤ 2*μ := by
    linarith only [k,abs_nonneg (1-3/2*(y 0)^2),abs_nonneg (y 3)]
  have q0 := cross_term (1-3/2*(y 0)^2) (x 0) (x 1)
  have q1 := cross_term (y 3) (x 0) (x 2)
  have q2 := cross_term (-y 2) (x 0) (x 3)
  have q3 := cross_term 1 (x 1) (x 2)
  rw [abs_neg] at q2
  rw [abs_one] at q3
  simp [product4,lin,energy]
  linarith only [q0,q1,q2,q3,
    mul_le_mul_of_nonneg_right k (sq_nonneg (x 0)),
    mul_le_mul_of_nonneg_right p (sq_nonneg (x 1)),
    mul_le_mul_of_nonneg_right f (sq_nonneg (x 2)),
    mul_le_mul_of_nonneg_right g (sq_nonneg (x 3))]

theorem energy_deriv {e : ℝ → V4} {v : V4} {t : ℝ} (h : HasDerivAt e v t) :
    HasDerivAt (fun s => energy (e s)) (2*product4 (e t) v) t := by
  have p := hasDerivAt_pi.mp h
  apply (((((p 0).pow 2).add ((p 1).pow 2)).add ((p 2).pow 2)).add
    ((p 3).pow 2)).congr_deriv
  unfold product4
  norm_num
  ring

theorem early_bound {Y : ℝ → State} {a b μ : ℝ} (hμ : 0 ≤ μ)
    (rows : ∀ s ∈ Ioo a b, EarlyRows (Y s) μ) : LinearBound early Y a b μ := by
  intro e r hab hr he hd
  by_contra! bad
  obtain ⟨p⟩ := contact_of_failure hab hμ hr he bad
  let F (s : ℝ) := p.B s ^ 2 - energy (e s)
  have inc : F a ≤ F p.T := by
    apply nondecreasing p.time.1.le
    · exact (p.cont.pow 2).continuousOn.sub
        (energy_cont.comp_continuousOn (he.mono (Icc_subset_Icc_right p.time.2)))
    intro t ht
    have st : t ∈ Ioo a b := ⟨ht.1,ht.2.trans_le p.time.2⟩
    obtain ⟨v,dv,rv⟩ := hd t st
    obtain ⟨w,dw,bw⟩ := p.slope t ht
    refine ⟨_,((dw.pow 2).sub (energy_deriv dv)),?_⟩
    have h := p.major t ⟨ht.1.le,ht.2.le⟩
    have hp := early.positive (e t)
    have hh := pow_le_pow_left₀ hp h 2
    rw [early_sq] at hh
    have frc := forcing (e t) _ rv
    have add : product4 (e t) (v - lin (Y t) (e t)) =
        product4 (e t) v - product4 (e t) (lin (Y t) (e t)) := by
      simp only [product4, Pi.sub_apply]
      ring
    rw [add] at frc
    change μ*p.B t + 2*r ≤ w at bw
    norm_num
    linarith only [frc,early_quadratic (rows t st) (e t),
      mul_le_mul_of_nonneg_left hh hμ, mul_le_mul_of_nonneg_right h hr,
      mul_le_mul_of_nonneg_left bw (hp.trans h)]
  have strict : energy (e a) < p.B a ^ 2 := by
    rw [←early_sq]
    exact pow_lt_pow_left₀ p.start (early.positive _) (by norm_num)
  unfold F at inc
  rw [←p.finish,early_sq] at inc
  linarith only [strict,inc]

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.early_bound
