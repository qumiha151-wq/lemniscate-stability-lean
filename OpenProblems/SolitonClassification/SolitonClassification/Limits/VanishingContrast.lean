import SolitonClassification.Limits.ProjectedDerivative

/-! # Two zero integrals over a common phase interval exclude a nonconstant circular variation -/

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

def heading (q t : ℝ) := -q*t/3

structure Neutral (q r L : ℝ) (f : ℝ → Input) : Prop where
  regular : Continuous (fun t => flux q (f t))
  closed : (∫ t in (0:ℝ)..L, Averaging.value (flux q (f t)) (r*t))=0

theorem exclude {q L : ℝ} {D : ℝ → Phased.State}
    (a : Phased.LinearPeriod (Phased.circle q) L D) (s : q^2=3*γ)
    {u v : ℕ → ℝ → Input} {r ℓ c : ℕ → ℝ} {ν : ℝ → ℝ}
    (b : ∀ n, Neutral q (r n) (ℓ n) (u n))
    (g : ∀ n, Neutral q (r n) (ℓ n) (v n))
    (i : Tendsto r atTop atTop) (j : Tendsto ℓ atTop (𝓝 L))
    (e : ∀ x, Tendsto (fun p => u p.1 p.2) (focus x) (𝓝 (base q (heading q x))))
    (f : ∀ x, Tendsto (fun p => v p.1 p.2) (focus x) (𝓝 (base q (heading q x))))
    (k : ∀ x, Tendsto (fun p => c p.1 • (u p.1 p.2-v p.1 p.2)) (focus x)
      (𝓝 (lift q (D x) (ν x)))) : False := by
  have z : Rapid atTop (fun n x => r n*x) := by
    simpa only [add_zero] using affine i (fun _ => 0)
  have m (x : ℝ) := strict q (heading q x)
  have t (x : ℝ) := scaled (m x) (e x) (f x) (k x)
  have h := z.contrast (k:=c) (u:=u) (v:=v) (s:=0) m e f k
    (fun n => continuous_const.mul continuous_id')
    (fun n => (b n).regular) (fun n => (g n).regular)
    (continuous_of_focus t) tendsto_const_nhds j
  have w (x : ℝ) : spin (2*heading q x)=rotation q x := by
    rw [heading,rotation,rate];congr 1;ring
  simp only [fun n => (b n).closed,fun n => (g n).closed,sub_zero,smul_zero,linear_mean,w] at h
  exact obstruction a s (tendsto_nhds_unique h tendsto_const_nhds)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.exclude
