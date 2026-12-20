import SolitonClassification.Limits.AngularSample

/-! # The scaled change of the integral along an active Jacobi field -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

theorem drift_gap {q L : ℝ} {D : ℝ → Phased.State}
    (a : Phased.LinearPeriod (Phased.circle q) L D) (s : q^2=3*γ)
    {u v : ℕ → ℝ → Input} {r ℓ c : ℕ → ℝ} {ν : ℝ → ℝ}
    (b : ∀ n, Continuous (fun t => flux q (u n t)))
    (g : ∀ n, Continuous (fun t => flux q (v n t)))
    (i : Tendsto r atTop atTop) (j : Tendsto ℓ atTop (𝓝 L))
    (e : ∀ x, Tendsto (fun p => u p.1 p.2) (focus x) (𝓝 (base q (heading q x))))
    (f : ∀ x, Tendsto (fun p => v p.1 p.2) (focus x) (𝓝 (base q (heading q x))))
    (k : ∀ x, Tendsto (fun p => c p.1 • (u p.1 p.2-v p.1 p.2)) (focus x)
      (𝓝 (lift q (D x) (ν x)))) :
    Tendsto (fun n => c n •
      ((∫ t in (0:ℝ)..ℓ n, Averaging.value (flux q (u n t)) (r n*t))-
       (∫ t in (0:ℝ)..ℓ n, Averaging.value (flux q (v n t)) (r n*t))))
      atTop (𝓝 ((L:ℂ)*(factor q*forward q (D 0)))) := by
  have z : Rapid atTop (fun n x => r n*x) := by
    simpa only [add_zero] using affine i (fun _ => 0)
  have m (x : ℝ) := strict q (heading q x)
  have t (x : ℝ) := scaled (m x) (e x) (f x) (k x)
  have h := z.contrast (k:=c) (u:=u) (v:=v) (s:=0) m e f k
    (fun n => continuous_const.mul continuous_id')
    b g
    (continuous_of_focus t) tendsto_const_nhds j
  have w (x : ℝ) : spin (2*heading q x)=rotation q x := by
    rw [heading,rotation,rate];congr 1;ring
  simp only [linear_mean,w,total a s] at h
  exact h

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.drift_gap
