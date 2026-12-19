import BernoulliFlow.ErrorJets

/-! # Quantitative uniform attraction to the translation orbit in every derivative -/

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

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

namespace Inside
variable (a : Inside c s)
include a

theorem distance_rapid : Rapid c (fun t _ => distance c t) := by
  refine ⟨0.058,weight c s,by norm_num,wp c s,?_⟩
  filter_upwards [eventually_ge_atTop s] with t st
  intro x
  rw [abs_of_nonneg (dist_nn c t),weight,dec,←exp_add]
  have i := decay c a.flow a.zero a.start a.close st
  rw [show 0.058*time c s+-0.058*time c t= -0.058*(time c t-time c s) by ring]
  exact i.trans (mul_le_of_le_one_left (exp_pos _).le (by linarith only [a.close]))

theorem raw_rapid (n : ℕ) : Rapid c (fun t _ => raw (errorJ c n t)) := by
  induction n with
  | zero =>
    apply a.distance_rapid.sqrt tp
    exact Eventually.of_forall (fun t _ => by rw [error_raw,abs_of_nonneg (dist_nn c t)])
  | succ n ih =>
    obtain ⟨M,p,b⟩ := a.raw_bound (n+2)
    apply ih.sqrt p
    filter_upwards [b] with t i
    intro _
    rw [abs_of_nonneg (un _),mul_comm]
    exact (errorJ_jet c n t).by_parts.trans (mul_le_mul_of_nonneg_left i (un _))

theorem jet_decay (n : ℕ) : Rapid c (errorJ c n) := by
  obtain ⟨M,p,b⟩ := a.raw_bound (n+1)
  obtain ⟨N,q,d⟩ := a.raw_bound n
  apply (a.raw_rapid n).sqrt (add_pos p q)
  filter_upwards [b,d] with t i j
  intro x
  rw [abs_of_nonneg (un _)]
  have h := (errorJ_jet c n t).coarse x
  have l : rms (errorJ c n t)^2 ≤ raw (errorJ c n t)^2 := by
    rw [rscale]
    exact le_mul_of_one_le_left (sq_nonneg _) (by unfold tau;linarith only [pi_gt_three])
  linarith only [h,l,mul_le_mul_of_nonneg_left i (un (errorJ c n t)),
    mul_le_mul_of_nonneg_left j (un (errorJ c n t))]

theorem compare_all (n : ℕ) : Compare c (curveJ c n) (modelJ c n) :=
  ⟨a.jet_decay n,modelJ_bound c n⟩
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.jet_decay
#print axioms BernoulliFlow.Evolution.Inside.compare_all
