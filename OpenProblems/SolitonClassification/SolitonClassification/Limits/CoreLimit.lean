import SolitonClassification.Limits.FactorLimit

/-! # Both components of the corrected value converge independently of the sampled phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

open Averaging

variable {x y w ε : ℕ → ℝ} {a b v : ℝ}
    (i : Tendsto x atTop (𝓝 a)) (j : Tendsto y atTop (𝓝 b))
    (k : Tendsto w atTop (𝓝 v)) (u : 0<v) (h : Tendsto ε atTop (𝓝 0))

include i j k u h

theorem parts_limit {f : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → Wave}
    (r : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (s : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (t : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) (θ : ℕ → ℝ) :
    Tendsto (fun n => w n*f (x n) (y n)+ε n*atPhase (F (x n) (y n)) (θ n)+
      ε n^2/w n*atPhase (G (x n) (y n)) (θ n)) atTop (𝓝 (v*f a b)) := by
  have m := i.prodMk_nhds j
  have z := (h.pow 2).div k u.ne'
  rw [zero_pow (by decide : (2:ℕ)≠0),zero_div] at z
  have d := ((k.mul ((r.tendsto _).comp m)).add
    (shifted_sample h ((s.tendsto _).comp m) θ)).add
    (shifted_sample z ((t.tendsto _).comp m) θ)
  rw [add_zero,add_zero] at d
  exact d

theorem core_limit (θ : ℕ → ℝ) :
    Tendsto (fun n => (coreRe (ε n) (x n) (y n) (w n) (θ n):ℂ)+
        (coreIm (ε n) (x n) (y n) (w n) (θ n):ℂ)*Complex.I)
      atTop (𝓝 ((v*f₀ a b:ℝ)+(↑(v*g₀ a b:ℝ):ℂ)*Complex.I)) := by
  have r : Continuous (fun p : ℝ × ℝ => f₂ p.1 p.2) := by unfold f₂ Quad.val;fun_prop
  have s : Continuous (fun p : ℝ × ℝ => g₂ p.1 p.2) := by unfold g₂ Quad.val;fun_prop
  have a := parts_limit i j k u h (f:=f₀) (F:=f₁) (by unfold f₀;fun_prop)
    (by unfold f₁;fun_prop) r θ
  have b := parts_limit i j k u h (f:=g₀) (F:=g₁) (by unfold g₀;fun_prop)
    (by unfold g₁;fun_prop) s θ
  exact ((Complex.continuous_ofReal.tendsto _).comp a).add
    (((Complex.continuous_ofReal.tendsto _).comp b).mul_const Complex.I)

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.parts_limit
#print axioms ClosedSimilarity.Limits.Selected.core_limit
