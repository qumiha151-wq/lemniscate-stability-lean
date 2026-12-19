import BernoulliFlow.PhysicalClock

/-! # Invariant closed ball and quantitative decrease in the actual flow -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

variable {s : ℝ} (hf : c.IsNormalFEF) (z : turn c=0)
include hf z

theorem within (hs : 0≤s) (b : distance c s ≤ 0.325^2) (st : s≤t) :
    distance c t < 0.32504^2 := by
  apply invariant (distance_c c) st (by linarith only [b])
  intro u hu h
  obtain ⟨d,l,p⟩ := contact_rate c hf z (hs.trans_lt hu.1) h.le
  exact ⟨d,l.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (clock_pos c u).le) (dist_nn c u)),p⟩

theorem weighted (hs : 0≤s) (b : distance c s ≤ 0.325^2) :
    AntitoneOn (fun u => distance c u*weight c u) (Ici s) := by
  intro x hx y _ xy
  apply no_rise_open ((distance_c c).fun_mul (weight_c c)) xy
  intro u hu
  have su : s<u := (show s≤x from hx).trans_lt hu.1
  obtain ⟨d,l,p⟩ := contact_rate c hf z (hs.trans_lt su) (within c hf z hs b su.le).le
  refine ⟨_,?_,p.mul (fun v => (wp c v).le) (weight_d c u)⟩
  linarith only [mul_le_mul_of_nonneg_right l (wp c u).le]

theorem decay (hs : 0≤s) (b : distance c s ≤ 0.325^2) (st : s≤t) :
    distance c t ≤ distance c s * exp (-0.058*(time c t-time c s)) := by
  have i : distance c t*weight c t ≤ distance c s*weight c s :=
    weighted c hf z hs b self_mem_Ici st st
  rw [show -0.058*(time c t-time c s)=0.058*time c s-0.058*time c t by ring,
    exp_sub,←mul_div_assoc]
  exact (le_div_iff₀ (wp c t)).mpr i

theorem stays (hs : 0≤s) (b : distance c s ≤ 0.325^2) (st : s≤t) :
    distance c t ≤ distance c s :=
  (decay c hf z hs b st).trans (mul_le_of_le_one_right (dist_nn c s)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sub_nonneg.mpr ((time_mono c).monotone st)))))

end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.weighted
#print axioms BernoulliFlow.Evolution.decay
#print axioms BernoulliFlow.Evolution.stays
