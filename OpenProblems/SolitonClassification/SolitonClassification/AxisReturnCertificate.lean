import SolitonClassification.AxisReturnProfiles
import SolitonClassification.Rotating.BanachRoot

/-! A verified real shooting box implies a closed unit-speed profile for the physical flow. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

abbrev Triple := Fin 3 → ℝ
def seed (u : Triple) := start (u 1) (u 0)
def residual (θ : ℝ) (u : Triple) : Triple :=
  ![rotatingV (seed u) (u 2),rotatingQ (seed u) (u 2),rotatingAngle (seed u) (u 2)-θ]

/-- All derivative and enclosure inputs refer to the actual three-variable shooting map. -/
theorem closed_evolution_of_box (θ : ℝ) (m : ℕ) (n : ℤ) (hm : 0<m)
    (hol : (m:ℝ)*(2*θ)=(n:ℝ)*(2*Real.pi))
    (c : Triple) (r η : ℝ) (q : ℝ≥0) (B : Triple →L[ℝ] Triple)
    (D : Triple → Triple →L[ℝ] Triple)
    (hr : 0≤r) (hq : q<1) (hB : Function.Injective B)
    (diff : ∀u∈closedBall c r,HasFDerivAt (residual θ) (D u) u)
    (contraction : ∀u∈closedBall c r,‖ContinuousLinearMap.id ℝ Triple-B.comp (D u)‖≤(q:ℝ))
    (shift : ‖B (residual θ c)‖≤η) (margin : η+(q:ℝ)*r≤r)
    (times : ∀u∈closedBall c r,0<u 2)
    (tubes : ∀u∈closedBall c r,∀s∈Icc 0 (u 2),rotatingTrajectory (seed u) s∈outerTube) :
    ∃u∈closedBall c r, residual θ u=0 ∧ (∀w∈closedBall c r,residual θ w=0 → w=u) ∧
      IsClosedRotatingProfile (seed u) ((m:ℝ)*(2*u 2)) ∧
      (∫s in 0..((m:ℝ)*(2*u 2)),rotatingK (seed u) s)=(n:ℝ)*(2*Real.pi) ∧
      ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution ((m:ℝ)*(2*u 2)) X Y ∧
        (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧
        (∀t,(∫s in 0..((m:ℝ)*(2*u 2)),curveSpeed (X t) (Y t) s)=dilationScale t*((m:ℝ)*(2*u 2))) := by
  obtain ⟨u,hu,e,unique⟩ := exists_unique_zero_of_preconditioned_bounds (residual θ) D B c r η q
    hr hq hB diff contraction shift margin
  have ev : 8*rotatingTrajectory (seed u) (u 2) 1=0 := congrFun e 0
  have eq : rotatingTrajectory (seed u) (u 2) 3=0 := congrFun e 1
  have ea : rotatingTrajectory (seed u) (u 2) 5-θ=0 := congrFun e 2
  refine ⟨u,hu,e,unique,axis_return_evolution (times u hu) hm (tubes u hu)
    ((mul_eq_zero.mp ev).resolve_left (by norm_num)) eq ?_⟩
  change (m:ℝ)*(2*rotatingTrajectory (seed u) (u 2) 5)=(n:ℝ)*(2*Real.pi)
  rwa [sub_eq_zero.mp ea]

#print axioms closed_evolution_of_box
end ClosedSimilarity.AxisReturn
