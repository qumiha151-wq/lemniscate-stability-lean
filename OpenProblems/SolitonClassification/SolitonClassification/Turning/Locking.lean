import SolitonClassification.Turning.Oscillation

/-! # Closure controls the derivative in mean square -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

namespace Reference
variable {ψ K J : ℝ → ℝ} (r : Reference ψ K J)
include r

theorem test {f : ℝ → ℝ} (c : Continuous f) :
    |av (fun t => f t*J t)+2.184*av (fun t => sin (ψ t)*f t)| ≤ 0.0055*rms f := by
  have a := r.cJ
  have b := r.cf
  let u (t : ℝ) := J t+2.184*sin (ψ t)
  have cu : Continuous u := by unfold u;fun_prop
  have i := (r_cs cu c).trans (mul_le_mul_of_nonneg_right
    (r_abs cu (by norm_num) r.jump) (rn f))
  unfold u at i
  simp only [add_mul] at i
  rw [av_add (by fun_prop) (by fun_prop),av_left,
    av_eq (f:=fun t => J t*f t) (g:=fun t => f t*J t) (fun _ => mul_comm _ _)] at i
  exact i

theorem project {f : ℝ → ℝ} (c : Continuous f) :
    |av (fun t => f t*J t)-1.18487*firstC f| ≤ 0.61*rms (high f) := by
  have a := r.cJ
  let u (t : ℝ) := J t-2.36974*co 1 t
  have cu : Continuous u := by unfold u;fun_prop
  have o : av (fun t => u t*low f t) = 0 :=
    band_cross _ _ _ cu r.first_zero r.second_zero
  have i := (r_cs cu (high_c c)).trans (mul_le_mul_of_nonneg_right
    r.remainder (rn (high f)))
  unfold high at i
  simp only [mul_sub] at i
  rw [av_sub (by fun_prop) (by fun_prop),o,sub_zero,
    av_eq (f:=fun t => u t*f t) (g:=fun t => f t*u t) (fun _ => mul_comm _ _)] at i
  unfold u at i
  simp only [mul_sub] at i
  rw [av_sub (by fun_prop) (by fun_prop),av_right] at i
  unfold firstC
  rw [←mul_assoc,show (1.18487:ℝ)*2=2.36974 by norm_num]
  exact i

end Reference

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Fixed
variable {θ k ψ K J : ℝ → ℝ} (z : Fixed θ k) (r : Reference ψ K J)
include z r

theorem integral :
    |av (fun t => (θ t-ψ t)*J t)| ≤
      0.0002184+1.092*rms (fun t => θ t-ψ t)^2+0.0055*rms (fun t => θ t-ψ t) := by
  have i := r.test (z.cf.fun_sub r.cf)
  have j := close_second z.cf r.cf z.close r.closure
  rw [abs_le] at i j ⊢
  constructor <;> linarith

theorem locked :
    1.18487*|firstC (fun t => θ t-ψ t)| ≤
      0.61*rms (high (fun t => θ t-ψ t))+1.092*rms (fun t => θ t-ψ t)^2+
      0.0002184+0.0055*rms (fun t => θ t-ψ t) := by
  have i := r.project (z.cf.fun_sub r.cf)
  have j := z.integral r
  rw [abs_le] at i j
  rw [←abs_of_pos (show (0:ℝ) < 1.18487 by norm_num),←abs_mul,abs_le]
  constructor <;> linarith

theorem quadratic :
    rms (fun t => k t-K t)^2 ≤ 0.0172+2.184*rms (fun t => θ t-ψ t)^2+
      0.011*rms (fun t => θ t-ψ t) := by
  rw [diff_energy z.toAxial r]
  linarith only [stress_budget z.cap,(abs_le.mp (z.integral r)).2]

theorem errors :
    Errors (firstC (fun t => θ t-ψ t)) (rms (high (fun t => θ t-ψ t)))
      (rms (low (fun t => θ t-ψ t))) (rms (fun t => θ t-ψ t)) (rms (fun t => k t-K t)) := by
  have h := z.toAxial.sub r.toAxial
  exact ⟨rn _,rn _,rn _,rn _,h.mass,z.seed r,h.principal,z.locked r,z.quadratic r⟩

end Fixed

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Fixed
variable {θ k ψ K J : ℝ → ℝ} (z : Fixed θ k) (r : Reference ψ K J)
include z r

theorem uniform (t : ℝ) : |θ t-ψ t| ≤ 0.4 := by
  have e := oscillation (z.toAxial.sub r.toAxial) t
  linarith only [e,(z.errors r).derivative]

theorem cubic :
    rms (fun t => k t-K t)^2 ≤ 0.0172+
      2.184*av (fun t => cos (ψ t)*(θ t-ψ t)^2)+
      0.728*0.4*rms (fun t => θ t-ψ t)^2+0.011*rms (fun t => θ t-ψ t) := by
  have i := close_third z.cf r.cf z.close r.closure (z.uniform r)
  have j := (abs_le.mp (r.test (z.cf.fun_sub r.cf))).2
  rw [diff_energy z.toAxial r]
  linarith only [stress_budget z.cap,i,j]

/-- Stability for every admissible reference, requiring only
closure and the bending energy cap on the tested angle. -/
theorem quantitative : rms (fun t => k t-K t) < 0.19 := by
  have e := (z.toAxial.sub r.toAxial).potential (continuous_cos.comp r.cf) r.major
  exact (z.errors r).close e (z.cubic r)

end Fixed

theorem aligned {θ k ψ K J : ℝ → ℝ} (h : ClosedAngle θ k)
    (cap : tau*rms k^2 ≤ 18) (r : Reference ψ K J) :
    ∃ a : ℝ, raw (fun t => k (t+a)-K t) ≤ 0.477 := by
  obtain ⟨a,z⟩ := h.fixed (period_d h.p h.d) cap
  exact ⟨a,small_raw (z.quantitative r)⟩

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Reference.test
#print axioms ClosedSimilarity.Turning.Reference.project
#print axioms ClosedSimilarity.Turning.Fixed.locked
#print axioms ClosedSimilarity.Turning.Fixed.errors
#print axioms ClosedSimilarity.Turning.Fixed.uniform
#print axioms ClosedSimilarity.Turning.Fixed.cubic
#print axioms ClosedSimilarity.Turning.Fixed.quantitative
#print axioms ClosedSimilarity.Turning.aligned
