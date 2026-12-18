import SolitonClassification.Turning.Tracking

/-! # Residual force of the comparison wave -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem ss_weight (a b : ℝ) (i j : ℤ) (t : ℝ) :
    a*si i t*(b*si j t) = (a*b/2)*(co (i-j) t-co (i+j) t) := by
  rw [show a*si i t*(b*si j t) = a*b*(si i t*si j t) by ring,si_prod];ring

def squareSeries (t : ℝ) :=
  2.8481312674*co 0 t+(-3.4853514914)*co 2 t+0.74182384*co 4 t+(-0.1198321312)*co 6 t+
  0.0165424224*co 8 t+(-0.0014104064)*co 10 t+0.000102144*co 12 t+(-0.0000056448)*co 14 t

theorem wave_square (t : ℝ) : wave t^2 = squareSeries t := by
  unfold squareSeries wave
  rw [sq]
  simp only [add_mul,mul_add,ss_weight]
  norm_num [co_neg]
  ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

def force (k a : ℝ → ℝ) (t : ℝ) := a t+k t^3/2
def residual (k a : ℝ → ℝ) (t : ℝ) := force k a t-0.72*k t

@[fun_prop] theorem force_c {k a : ℝ → ℝ} (p : Continuous k) (q : Continuous a) :
    Continuous (force k a) := by unfold force;fun_prop

@[fun_prop] theorem residual_c {k a : ℝ → ℝ} (p : Continuous k) (q : Continuous a) :
    Continuous (residual k a) := by unfold residual;fun_prop

def residualSeries (t : ℝ) :=
  1.668489337001525*si 1 t+
  (-0.198576167602775)*si 3 t+
  0.021910885262456*si 5 t+
  0.002549220012096*si 7 t+
  0.027664045925496*si 9 t+
  (-0.003597575640576)*si 11 t+
  0.00038975753376*si 13 t+
  (-0.000035166181184)*si 15 t+
  0.000002359332864*si 17 t+
  (-0.00000012870144)*si 19 t+
  0.000000004741632*si 21 t

theorem wave_residual : residual wave accel = residualSeries := by
  funext t
  rw [residual,force,show wave t^3=wave t*wave t^2 by ring,wave_square]
  unfold accel wave squareSeries residualSeries
  simp only [add_mul,mul_add,sc_weight]
  norm_num [si_neg,si_z]
  ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem residual_mean : rms residualSeries^2 ≤ 1.413 := by
  rw [rsq];unfold residualSeries
  simp only [sq]
  av_ring
  norm_num

theorem wave_raw : raw (residual wave accel) ≤ 3 := by
  rw [wave_residual]
  apply (sq_le_sq₀ (un _) (by norm_num)).mp
  rw [rscale]
  linarith only [mul_le_mul tu residual_mean (sq_nonneg _) (by norm_num)]

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.wave_square
#print axioms ClosedSimilarity.Turning.wave_residual
#print axioms ClosedSimilarity.Turning.residual_mean
#print axioms ClosedSimilarity.Turning.wave_raw
