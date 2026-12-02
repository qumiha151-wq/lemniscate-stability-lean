import SolitonClassification.AxisShootingDerivative

/-! The two transported columns are the physical arclength variations integrated in the interval checker. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn
open Set Metric SolitonClassification.Rotating
set_option backward.isDefEq.respectTransparency false

abbrev PhysicalFive := Fin 5 → ℝ
def physicalPart (a : State) : PhysicalFive := ![a 0,8*a 1,a 2,a 3,a 5]
def variationalField (z h : PhysicalFive) : PhysicalFive :=
  ![h 1,-3*(z 0)^2*h 0/2-h 2,-h 0*z 3-z 0*h 3,h 0*z 2+z 0*h 2,h 0]

theorem physical_column_initial (u w : Triple) : physicalPart (column u w 0)=![w 1,0,-w 0,0,0] := by
  ext i;fin_cases i <;> simp [column_initial,seedMap_apply,physicalPart,seed,start]

private theorem column_parameter_zero {u : Triple} (w : Triple) {δ : ℝ} (ht : 0<u 2) (hd : 0<δ)
    (tube : ∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) δ)
    {t : ℝ} (h : t∈Icc 0 (u 2)) : column u w t 4=0 := by
  obtain ⟨U,R,tU,r,H⟩ := extended_tube_of_margin ht hd tube
  have D := supportFlow_hasFDerivAt_initial 1 (by norm_num) H (Metric.mem_ball_self r) ⟨h.1,h.2.trans tU.le⟩
  let P : State →L[ℝ] ℝ := ContinuousLinearMap.proj 4
  have dp := P.hasFDerivAt.comp (seed u) D
  have eq : (fun a : State => supportFlow 1 (by norm_num) t a 4) = P :=
    funext fun a => rotatingTrajectory_parameter_constant a t
  change HasFDerivAt (fun a : State => supportFlow 1 (by norm_num) t a 4) _ (seed u) at dp
  rw [eq] at dp
  have same := dp.unique P.hasFDerivAt
  have val := congrArg (fun M : State →L[ℝ] ℝ => M (seedMap w)) same
  exact val.trans (by simp [P,seedMap_apply,seed,start])

theorem column_physical_ode {u : Triple} (w : Triple) {δ : ℝ} (ht : 0<u 2) (hd : 0<δ)
    (tube : ∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) δ)
    {t : ℝ} (h : t∈Icc 0 (u 2)) :
    HasDerivWithinAt (fun s => physicalPart (column u w s))
      (variationalField (physicalPart (rotatingTrajectory (seed u) t)) (physicalPart (column u w t))) (Ici t) t := by
  have d := column_variational_ode w ht hd tube h
  have p := column_parameter_zero w ht hd tube h
  have zero : rotatingTrajectory (seed u) t 4=0 := rotatingTrajectory_parameter_constant (seed u) t
  have dc := hasDerivWithinAt_pi.mp d
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [physicalPart,variationalField,field_fderiv_apply,linear] using dc 0
  · convert! (dc 1).const_mul 8 using 1
    simp [physicalPart,variationalField,field_fderiv_apply,linear,p,zero];ring
  · convert! dc 2 using 1
    simp [physicalPart,variationalField,field_fderiv_apply,linear];ring
  · convert! dc 3 using 1
    simp [physicalPart,variationalField,field_fderiv_apply,linear];ring
  · simpa [physicalPart,variationalField,field_fderiv_apply,linear] using dc 5

def endpointColumn (u w : Triple) : Triple :=
  let z := physicalPart (rotatingTrajectory (seed u) (u 2))
  let h := physicalPart (column u w (u 2))
  ![h 1+w 2*(-(z 0)^3/2-z 2),h 3+w 2*(1+z 0*z 2),h 4+w 2*z 0]

theorem jacobian_eq_endpointColumn (u w : Triple) (tube : rotatingTrajectory (seed u) (u 2)∈outerTube) :
    shotJacobian u w=endpointColumn u w := by
  rw [shotJacobian_apply u w tube]
  have p : rotatingTrajectory (seed u) (u 2) 4=0 := rotatingTrajectory_parameter_constant _ _
  ext i;fin_cases i <;> simp [endpointColumn,outputMap,physicalPart,field,column,p,Matrix.vecHead,Matrix.vecTail] <;> ring

#print axioms column_physical_ode
#print axioms jacobian_eq_endpointColumn
end ClosedSimilarity.AxisReturn
