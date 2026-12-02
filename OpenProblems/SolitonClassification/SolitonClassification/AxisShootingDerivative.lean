import SolitonClassification.AxisReturnCertificate
import SolitonClassification.Rotating.FlowBootstrapGeometry
import SolitonClassification.Rotating.FlowVariationalODE

/-! The endpoint differential of an axis shot includes both initial-data variations and the moving endpoint. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn
open Set Metric SolitonClassification.Rotating
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

def seedMap : Triple →L[ℝ] State := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj 1,0,-ContinuousLinearMap.proj 0,0,0,0]
def inputMap : Triple →L[ℝ] (ℝ×State) := (ContinuousLinearMap.proj 2).prod seedMap
def outputMap : State →L[ℝ] Triple := ContinuousLinearMap.pi
  ![(8:ℝ) • ContinuousLinearMap.proj 1,ContinuousLinearMap.proj 3,ContinuousLinearMap.proj 5]

theorem seedMap_apply (u : Triple) : seedMap u=seed u := by
  ext i; fin_cases i <;> simp [seedMap,seed,start]

def shotJacobian (u : Triple) : Triple →L[ℝ] Triple :=
  outputMap.comp ((supportFlowDifferential 1 (by norm_num) (inputMap u)).comp inputMap)

theorem extended_tube_of_margin {a : State} {T δ : ℝ} (hT : 0<T) (hδ : 0<δ)
    (hm : ∀s∈Icc 0 T,outerTubeMargin (rotatingTrajectory a s) δ) :
    ∃U R : ℝ, T<U ∧ 0<R ∧ FlowTubeNeighborhood 1 (by norm_num) U a R := by
  let U := T+δ/300
  let R := (δ/2)/Real.exp (17*U)
  have hR : 0<R := by dsimp [R];positivity
  have hU : T<U := by dsimp [U];linarith
  refine ⟨U,R,hU,hR,?_⟩
  intro b hb t ht
  have D := supportFlow_distance 1 (by norm_num) b a ht.1
  have E : Real.exp (17*t)≤Real.exp (17*U) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have A : dist (supportFlow 1 (by norm_num) t b) (supportFlow 1 (by norm_num) t a)≤δ/2 := by
    apply D.trans
    calc dist b a*Real.exp (17*t) ≤ R*Real.exp (17*U) :=
           mul_le_mul (Metric.mem_ball.mp hb).le E (Real.exp_pos _).le hR.le
         _ = δ/2 := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  by_cases h : t≤T
  · apply outerTube_of_margin (hm t ⟨ht.1,h⟩)
    rw [← dist_eq_norm]; exact A.trans (by linarith)
  · apply outerTube_of_margin (hm T ⟨hT.le,le_rfl⟩)
    rw [← dist_eq_norm]
    have D2 := (supportFlow_time_lipschitz 1 (by norm_num) a).dist_le_mul t T
    have tm : dist t T = t-T := by rw [Real.dist_eq,abs_of_nonneg (by linarith)]
    rw [tm] at D2
    change dist (supportFlow 1 (by norm_num) t a) (supportFlow 1 (by norm_num) T a)≤75*(t-T) at D2
    apply (dist_triangle _ (supportFlow 1 (by norm_num) t a) _).trans
    change dist _ _ + dist _ (supportFlow 1 (by norm_num) T a) ≤ δ
    dsimp [U] at ht
    linarith [ht.2]

/-- A single strictly interior trajectory suffices for genuine joint differentiation, including at its terminal time. -/
theorem residual_hasStrictFDerivAt (θ : ℝ) {u : Triple} {δ : ℝ} (ht : 0<u 2) (hd : 0<δ)
    (tube : ∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) δ) :
    HasStrictFDerivAt (residual θ) (shotJacobian u) u := by
  obtain ⟨U,R,tU,r,H⟩ := extended_tube_of_margin ht hd tube
  have hp : inputMap u ∈ Ioo 0 U ×ˢ Metric.ball (seed u) (R/4) := by
    refine ⟨⟨ht,tU⟩,?_⟩
    change seedMap u∈Metric.ball (seed u) (R/4)
    rw [seedMap_apply];exact mem_ball_self (by positivity)
  have d := supportFlow_hasStrictFDerivAt_joint 1 (by norm_num) U r H hp
  have chain := ((outputMap.hasStrictFDerivAt.comp u (d.comp u inputMap.hasStrictFDerivAt)).sub_const
      (![0,0,θ] : Triple))
  convert! chain using 1
  funext v i
  fin_cases i <;> simp [residual,outputMap,inputMap,seedMap_apply,rotatingV,rotatingQ,rotatingAngle,rotatingTrajectory]

/-- The two initial columns are derivatives of the actual solution. Varying time contributes the physical vector field. -/
theorem shotJacobian_apply (u w : Triple) (tube : rotatingTrajectory (seed u) (u 2)∈outerTube) :
    shotJacobian u w=outputMap (w 2 • field (rotatingTrajectory (seed u) (u 2)) +
      fderiv ℝ (supportFlow 1 (by norm_num) (u 2)) (seed u) (seedMap w)) := by
  simp [shotJacobian,supportFlowDifferential,inputMap,seedMap_apply,signedClippedField,
    show clippedField (supportFlow 1 (by norm_num) (u 2) (seed u))=field (rotatingTrajectory (seed u) (u 2)) from clippedField_eq tube]

def column (u w : Triple) (t : ℝ) : State :=
  fderiv ℝ (supportFlow 1 (by norm_num) t) (seed u) (seedMap w)

theorem column_initial (u w : Triple) : column u w 0=seedMap w := by
  simp [column,supportFlow_fderiv_initial]

theorem column_variational_ode {u : Triple} (w : Triple) {δ : ℝ} (ht : 0<u 2) (hd : 0<δ)
    (tube : ∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) δ)
    {t : ℝ} (h : t∈Icc 0 (u 2)) :
    HasDerivWithinAt (column u w) ((fderiv ℝ field (rotatingTrajectory (seed u) t)) (column u w t)) (Ici t) t := by
  obtain ⟨U,R,tU,r,H⟩ := extended_tube_of_margin ht hd tube
  have d := supportFlow_fderiv_hasDerivWithinAt 1 (by norm_num) H (Metric.mem_ball_self r)
    (show t∈Ico 0 U from ⟨h.1,h.2.trans_lt tU⟩)
  have cw : HasDerivWithinAt (fun _ : ℝ => seedMap w) 0 (Ici t) t :=
    (hasDerivAt_const t (seedMap w)).hasDerivWithinAt
  unfold column
  convert! d.clm_apply cw using 1
  simp [flowLinearCoefficient,rotatingTrajectory]

#print axioms residual_hasStrictFDerivAt
#print axioms shotJacobian_apply
#print axioms column_variational_ode
end ClosedSimilarity.AxisReturn
