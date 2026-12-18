import SolitonClassification.Turning.Locking

/-! # An explicit comparison angle with four harmonics -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- Four odd modes suffice to provide an explicit comparison angle. -/
def ang (t : ℝ) :=
  (-2.36974)*co 1 t+0.09408*co 3 t+(-0.00608)*co 5 t+0.00048*co 7 t

@[fun_prop] theorem ang_c : Continuous ang := by unfold ang;fun_prop

theorem ang_p : Function.Periodic ang tau := by
  intro t;unfold ang;simp only [co_p _ t]

def wave (t : ℝ) :=
  2.36974*si 1 t+(-0.28224)*si 3 t+0.0304*si 5 t+(-0.00336)*si 7 t

@[fun_prop] theorem wave_c : Continuous wave := by unfold wave;fun_prop

theorem wave_p : Function.Periodic wave tau := by
  intro t;unfold wave;simp only [si_p _ t]

def slope (t : ℝ) :=
  2.36974*co 1 t+(-0.84672)*co 3 t+0.152*co 5 t+(-0.02352)*co 7 t

@[fun_prop] theorem slope_c : Continuous slope := by unfold slope;fun_prop

theorem slope_p : Function.Periodic slope tau := by
  intro t;unfold slope;simp only [co_p _ t]

def accel (t : ℝ) :=
  (-2.36974)*si 1 t+2.54016*si 3 t+(-0.76)*si 5 t+0.16464*si 7 t

@[fun_prop] theorem accel_c : Continuous accel := by unfold accel;fun_prop

theorem accel_p : Function.Periodic accel tau := by
  intro t;unfold accel;simp only [si_p _ t]

theorem ang_d (t : ℝ) : HasDerivAt ang (wave t) t := by
  apply (((((co_d 1 t).const_mul (-2.36974)).add
    ((co_d 3 t).const_mul 0.09408)).add
    ((co_d 5 t).const_mul (-0.00608))).add
    ((co_d 7 t).const_mul 0.00048)).congr_deriv
  unfold wave;push_cast;ring

theorem wave_d (t : ℝ) : HasDerivAt wave (slope t) t := by
  apply (((((si_d 1 t).const_mul 2.36974).add
    ((si_d 3 t).const_mul (-0.28224))).add
    ((si_d 5 t).const_mul 0.0304)).add
    ((si_d 7 t).const_mul (-0.00336))).congr_deriv
  unfold slope;push_cast;ring

theorem slope_d (t : ℝ) : HasDerivAt slope (accel t) t := by
  apply (((((co_d 1 t).const_mul 2.36974).add
    ((co_d 3 t).const_mul (-0.84672))).add
    ((co_d 5 t).const_mul 0.152)).add
    ((co_d 7 t).const_mul (-0.02352))).congr_deriv
  unfold accel;push_cast;ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem model_angle : Axial ang wave := by
  refine ⟨ang_p,ang_d,wave_c,?_,?_⟩
  · unfold ang;av_ring;norm_num
  · unfold ang;av_ring;norm_num

theorem model_first : firstC ang = -2.36974 := by
  unfold firstC ang;av_ring;norm_num

theorem model_tail : rms (rest ang) ≤ 0.067 := by
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq];unfold rest;rw [model_first];unfold ang
  simp only [sq];av_ring;norm_num

theorem model_energy : rms wave^2 = 2.8481312674 := by
  rw [rsq];unfold wave
  simp only [sq];av_ring;norm_num

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem model_remainder : rms (fun t => slope t-2.36974*co 1 t) ≤ 0.61 := by
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq];unfold slope
  simp only [sq];av_ring;norm_num

theorem model_one : orth (fun t => slope t-2.36974*co 1 t) 1 := by
  unfold orth slope
  constructor <;> av_ring <;> norm_num

theorem model_two : orth (fun t => slope t-2.36974*co 1 t) 2 := by
  unfold orth slope
  constructor <;> av_ring <;> norm_num

theorem wave_bound (t : ℝ) : |wave t| ≤ 2.686 := by
  unfold wave
  have a := abs_le.mp (si_b 1 t)
  have b := abs_le.mp (si_b 3 t)
  have c := abs_le.mp (si_b 5 t)
  have d := abs_le.mp (si_b 7 t)
  rw [abs_le]
  constructor <;> linarith

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.ang_d
#print axioms ClosedSimilarity.Turning.wave_d
#print axioms ClosedSimilarity.Turning.slope_d
#print axioms ClosedSimilarity.Turning.model_angle
#print axioms ClosedSimilarity.Turning.model_first
#print axioms ClosedSimilarity.Turning.model_tail
#print axioms ClosedSimilarity.Turning.model_energy
#print axioms ClosedSimilarity.Turning.model_remainder
#print axioms ClosedSimilarity.Turning.model_one
#print axioms ClosedSimilarity.Turning.model_two
#print axioms ClosedSimilarity.Turning.wave_bound
