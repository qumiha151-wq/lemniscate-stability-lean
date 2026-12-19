import SolitonClassification.Limits.MovingIntegral

/-! # Convergence of both stress integrals with moving endpoints -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def frequency (W : ℝ → ℂ) (s t : ℝ) := √2/cycle*(∫ x in s..t,radius W x)

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem high : Tendsto (fun n => (p n).H) atTop atTop := by
  exact a.fast.congr fun n => (p n).A_sq

theorem vanish : Tendsto (fun n => mesh (p n).H) atTop (𝓝 0) := by
  simpa only [Function.comp_def,mesh,neg_div] using
    (tendsto_rpow_neg_atTop (show 0<(1:ℝ)/3 by norm_num)).comp a.high

theorem vanish_error {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s))
    (j : Tendsto v atTop (𝓝 t)) (C : ℝ) {k : ℕ} (e : k≠0) :
    Tendsto (fun n => C*(1/(p n).H+mesh (p n).H^k*(v n-u n))) atTop (𝓝 0) := by
  have x := ((tendsto_inv_atTop_zero.comp a.high).add ((a.vanish.pow k).mul (j.sub i))).const_mul C
  simpa only [Function.comp_def,zero_pow e,one_div,zero_mul,zero_add,mul_zero] using x

theorem frequency_limit {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s))
    (j : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => (p n).arcFrequency (u n) (v n)) atTop (𝓝 (frequency W s t)) := by
  have k := moving_integral (f:=fun n x => √((p n).slow.w x)) (g:=radius W) (B:=1) i j
    (fun n => (p n).slow.w_c.sqrt) (fun n x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr ((p n).slow_unit x)) (fun x => (a.norm x).sqrt)
  exact (k.const_mul (√2/cycle)).congr fun n => ((p n).frequency_eq _ _).symm

theorem stress_limit {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s))
    (j : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => (p n).arcStress (u n) (v n)) atTop
      (𝓝 (∫ x in s..t, ‖W x‖)) := by
  exact moving_integral (f:=fun n => (p n).slow.w) (g:=fun x => ‖W x‖) (B:=1) i j
    (fun n => (p n).slow.w_c) (fun n x => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((p n).slow.w_nn _)]
      exact (p n).slow_unit x) a.norm

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.frequency_limit
#print axioms ClosedSimilarity.Limits.Convergence.stress_limit
