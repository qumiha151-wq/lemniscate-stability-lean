import BernoulliFlow.ContractionLaw

/-! # Control of the scale-invariant bending on the closed ball -/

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

theorem product_κ (ht : 0≤t) :
    tau^2*rms (κ c t)^2=2*c.normalizedProduct t := by
  rw [κ_eq]
  change tau^2*rms (Physical.k (asPlane (profile c t)))^2=_
  rw [Entry.rescale,product_match,profile_eq c ht,
    (c.regularPositionAt ht).closedFrenetCurve_energy]
  change 2*c.energy t*c.length t=2*(c.energy t*c.length t)
  ring

theorem rms_in_tube (b : distance c t ≤ 0.325^2) : rms (κ c t) ≤ 2.025 := by
  obtain ⟨s,m⟩ := dist_best c t
  have p : rms (fun x => κ c t (x+s)-K x) ≤ 0.325 :=
    (sq_le_sq₀ (rn _) (by norm_num)).mp (m.le.trans b)
  have u : rms K ≤ 1.7 := by
    apply (sq_le_sq₀ (rn _) (by norm_num)).mp
    linarith only [K_budget.2]
  have k : Continuous (fun x => κ c t (x+s)) := (κ_c c t).comp (continuous_id'.add continuous_const)
  have j := rms_add (k.fun_sub K_c) K_c
  simp only [sub_add_cancel,rms_shift (κ_p c t)] at j
  linarith only [p,u,j]

theorem product_bound (ht : 0≤t) (b : distance c t ≤ 0.325^2) :
    2*c.normalizedProduct t≤5*tau^2 := by
  rw [←product_κ c ht]
  have i := pow_le_pow_left₀ (rn _) (rms_in_tube c b) 2
  linarith only [mul_le_mul_of_nonneg_left i (sq_nonneg tau),sq_nonneg tau]

/-- At an arbitrary nonnegative time the flow enters this closed distance ball. -/
structure Inside (s : ℝ) : Prop where
  flow : c.IsNormalFEF
  zero : turn c=0
  start : 0≤s
  close : distance c s ≤ 0.325^2

theorem from_energy (hf : c.IsNormalFEF) (z : turn c=0) (ht : 0≤t)
    (b : 2*c.normalizedProduct t≤4*π^2+74) : Inside c t :=
  ⟨hf,z,ht,by linarith only [distance_entry c hf z ht b]⟩

namespace Inside
variable {c} {s : ℝ} (a : Inside c s)
include a

theorem at_time (st : s≤t) : Inside c t :=
  ⟨a.flow,a.zero,a.start.trans st,(stays c a.flow a.zero a.start a.close st).trans a.close⟩
theorem bound (st : s≤t) : 2*c.normalizedProduct t≤5*tau^2 :=
  product_bound c (a.start.trans st) (a.at_time st).close
theorem regularity : (Smoothing.Family.ofCurve c).Controlled :=
  Smoothing.Family.curve_controlled c a.flow (eventually_atTop.mpr ⟨s,fun _ => a.bound⟩)
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.product_κ
#print axioms BernoulliFlow.Evolution.from_energy
#print axioms BernoulliFlow.Evolution.Inside.regularity
