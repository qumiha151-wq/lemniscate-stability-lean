import SolitonClassification.FrozenIncoming

noncomputable section
open Real Set
set_option maxHeartbeats 800000
namespace ClosedSimilarity.FrozenStress.Incoming
variable {z : Orbit} (u : Incoming z)

private theorem half_angle {x : ℝ} (ar : u.arc x) :
    0 ≤ cos (u.θ x/2) ∧ cos (u.θ x/2) ≤ 1 ∧ 0 ≤ z.f x ∧
    z.g x = 2*cos (u.θ x/2)^2-1 ∧
    z.f x^2 = 2*cos (u.θ x/2)^2*(1-z.g x) := by
  obtain ⟨p,b,_⟩ := ar x le_rfl
  have c := Real.cos_two_mul (u.θ x/2)
  rw [show 2*(u.θ x/2) = u.θ x by ring,← u.gc] at c
  have f : 0 ≤ z.f x := by rw [u.fs]; exact Real.sin_nonneg_of_nonneg_of_le_pi p.le b
  have unit : z.f x^2+z.g x^2 = 1 := by simpa only [Orbit.f,Orbit.g,neg_sq] using z.unit x
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith only [p,Real.pi_pos], by linarith only [b]⟩,
    Real.cos_le_one _,f,c,?_⟩
  linear_combination unit + (1-z.g x) * c

theorem lower_ratio {x C : ℝ} (ar : u.arc x) (cp : 1 ≤ C)
    (bound : z.k x^2/2 ≤ C^2 * (1-z.g x)) : z.k x * cos (u.θ x/2) ≤ C * z.f x := by
  obtain ⟨_,_,f,_,tr⟩ := u.half_angle ar
  have k := mul_le_mul_of_nonneg_right bound (sq_nonneg (cos (u.θ x/2)))
  have eq := congrArg (fun v : ℝ => C^2 * v) tr
  have pos := mul_nonneg (show 0 ≤ C by linarith) f
  nlinarith only [k,eq,pos,sq_nonneg (z.k x * cos (u.θ x/2) - C*z.f x)]

theorem greater_than_sine {x C : ℝ} (ar : u.arc x) (cp : 1 ≤ C)
    (lo : u.low x ≤ C * (z.k x^2/2)) : z.f x ≤ C * z.k x := by
  obtain ⟨nn,_,_,gc,fr⟩ := u.half_angle ar
  let w := cos (u.θ x/2)
  have id : 2*u.low x - z.f x^2 = (4/3)*(1-w)^2*(3*w^2+6*w+2) := by
    unfold low w
    rw [fr,gc]
    ring
  have pol : 0 ≤ (4/3)*(1-w)^2*(3*w^2+6*w+2) := by unfold w; positivity
  have inc := mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith only [cp]) (sq_nonneg (z.k x))
  have pos := mul_nonneg (show 0 ≤ C by linarith) (ar x le_rfl).2.2.le
  nlinarith only [lo,id,pol,inc,pos]

theorem upper_ratio {x : ℝ} (ar : u.arc x) (lo : u.low x ≤ z.k x^2/2) :
    z.f x ≤ 1.225 * z.k x * cos (u.θ x/2) := by
  obtain ⟨nn,cap,_,gc,fr⟩ := u.half_angle ar
  let w := cos (u.θ x/2)
  have id : 3*w^2*u.low x - z.f x^2 = 4*w^3*(1-w) := by
    unfold low w
    rw [fr,gc]
    ring
  have pos : 0 ≤ 1.225 * z.k x * w := by
    have kp := (ar x le_rfl).2.2
    unfold w
    positivity
  have pol : 0 ≤ 4*w^3*(1-w) := mul_nonneg (by unfold w; positivity) (sub_nonneg.mpr cap)
  change z.f x ≤ 1.225 * z.k x * w
  have a := mul_le_mul_of_nonneg_left lo (sq_nonneg w)
  nlinarith only [id,pol,pos,a,sq_nonneg (z.k x*w)]

end ClosedSimilarity.FrozenStress.Incoming
#print axioms ClosedSimilarity.FrozenStress.Incoming.upper_ratio
