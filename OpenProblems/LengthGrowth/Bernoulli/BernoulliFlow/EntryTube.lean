import BernoulliFlow.EntryPhase

/-! # A coarse tangent-angle estimate from closure -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

theorem coarse {x D H P : ℝ} (dn : 0 ≤ D)
    (s : H^2 ≤ 0.56)
    (g : 4*H^2-1.5*x^2+5*D^2 ≤ P^2)
    (p : 1.18487*|x| ≤ 0.61*D+1.092*H^2+0.0002184+0.0055*H)
    (r : P^2 ≤ 0.0268+2.184*H^2+0.011*H) :
    H ≤ 0.13 ∧ P ≤ 0.26 := by
  have l : H ≤ 0.75 := le_trans (le_abs_self _) (abs_le_of_sq_le_sq
    (by linarith only [s]) (by norm_num))
  have u : |x| ≤ 0.52*D+0.93*H^2+0.004 := by linarith only [l,p,dn,sq_nonneg H]
  have a : 1.5*x^2 ≤ 5*D^2+1.5*(H^2+0.005)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) u 2
    rw [sq_abs] at h
    linarith only [h,sq_nonneg (2.1*D-0.35*(H^2+0.005)),sq_nonneg D,
      sq_nonneg H,sq_nonneg (H^2),dn]
  have b : H^2 ≤ 0.0169 := by
    by_contra! h
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr s),
      h,sq_nonneg (H-0.13),g,r,a]
  have c : H ≤ 0.13 := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith only [b]) (by norm_num))
  exact ⟨c,(le_abs_self _).trans (abs_le_of_sq_le_sq
      (by linarith only [b,c,r]) (by norm_num))⟩

variable {θ k : ℝ → ℝ} (z : Aligned θ k)
include z

theorem integral :
    |av (fun t => (θ t-ang t)*Turning.slope t)| ≤
      0.0002184+1.092*rms (fun t => θ t-ang t)^2+0.0055*rms (fun t => θ t-ang t) := by
  have i := explicit_reference.test (z.cf.fun_sub ang_c)
  have j := close_second z.cf ang_c z.close explicit_reference.closure
  rw [abs_le] at i j ⊢
  constructor <;> linarith

theorem locked :
    1.18487*|firstC (fun t => θ t-ang t)| ≤
      0.61*rms (high (fun t => θ t-ang t))+1.092*rms (fun t => θ t-ang t)^2+
      0.0002184+0.0055*rms (fun t => θ t-ang t) := by
  have i := explicit_reference.project (z.cf.fun_sub ang_c)
  have j := integral z
  rw [abs_le] at i j
  rw [←abs_of_pos (show (0:ℝ) < 1.18487 by norm_num),←abs_mul,abs_le]
  constructor <;> linarith

theorem quadratic :
    rms (fun t => k t-wave t)^2 ≤ 0.0268+2.184*rms (fun t => θ t-ang t)^2+
      0.011*rms (fun t => θ t-ang t) := by
  rw [diff_energy z.toAxial explicit_reference]
  linarith only [z.cap,(abs_le.mp (integral z)).2]

theorem tube : rms (fun t => θ t-ang t) ≤ 0.13 ∧ ∀ t,|θ t-ang t| ≤ 0.5 := by
  have v := z.toAxial.sub model_angle
  have e := coarse (rn _) (seed z) v.principal (locked z) (quadratic z)
  exact ⟨e.1,fun t => by linarith only [oscillation v t,e.2]⟩

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.coarse
#print axioms BernoulliFlow.Entry.locked
#print axioms BernoulliFlow.Entry.tube
