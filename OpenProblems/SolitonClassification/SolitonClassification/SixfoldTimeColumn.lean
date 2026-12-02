import SolitonClassification.SixfoldTapeBounds

/-! The duration column is determined by the actual two endpoint coordinates. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating
open SolitonClassification.Reflected (BoxContains boxFn mesh Flow flow_restart)
set_option backward.isDefEq.respectTransparency false

theorem endpoint_coordinates {h : ℚ} (C : Chain h broadStart broadEnd (center 2+radius))
    {u : Triple} (hu : u∈box) :
    let z := rotatingTrajectory (seed u) (u 2);
    -2.218≤z 0 ∧ z 0≤ -2.216 ∧ -0.693≤z 2 ∧ z 2≤ -0.690 := by
  let U := center 2+radius
  let x := rotatingTrajectory (seed u)
  have hr : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have t := (norm_le_pi_norm (u-center) 2).trans hr
  change |u 2-center 2|≤radius at t
  have delta : 0≤U-u 2 ∧ U-u 2≤2*radius := by dsimp [U];constructor <;> linarith [(abs_le.mp t).1,(abs_le.mp t).2]
  have m (i : Fin 6) : |x U i-x (u 2) i|≤coordinateSpeed i*(2*radius) := by
    have d := supportFlow_coordinate_displacement 1 (by norm_num) (x (u 2)) (U-u 2) i
    change |Flow (U-u 2) (Flow (u 2) (seed u)) i - x (u 2) i|≤_ at d
    rw [← flow_restart,show u 2+(U-u 2)=U by ring,abs_of_nonneg delta.1] at d
    exact d.trans (mul_le_mul_of_nonneg_left delta.2 (coordinateSpeed_nonneg _))
  have e := C.endpoint _ (expanded_start hu)
  have k := e 0;have p := e 2
  change (boxFn broadEnd 0).Contains mesh (x U 0) at k
  change (boxFn broadEnd 2).Contains mesh (x U 2) at p
  norm_num [boxFn,broadEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at k p
  have mk := m 0; have mp := m 2
  change |x U 0-x (u 2) 0|≤36*(2*radius) at mk
  change |x U 2-x (u 2) 2|≤75*(2*radius) at mp
  norm_num [radius,abs_le] at mk mp
  change -2.218≤x (u 2) 0 ∧ x (u 2) 0≤ -2.216 ∧ -0.693≤x (u 2) 2 ∧ x (u 2) 2≤ -0.690
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem moving_time_column {h : ℚ} (C : Chain h broadStart broadEnd (center 2+radius))
    {u : Triple} (hu : u∈box) : ∀i : Fin 3,|endpointColumn u (basis 2) i-reference i 2|≤1/100 := by
  let z := rotatingTrajectory (seed u) (u 2)
  have c : seedMap (basis 2)=0 := by ext i;fin_cases i <;> simp [seedMap,basis]
  have v : column u (basis 2) (u 2)=0 := by simp [column,c]
  have value : endpointColumn u (basis 2)=![-(z 0)^3/2-z 2,1+z 0*z 2,z 0] := by
    simp only [endpointColumn,v]
    ext i;fin_cases i <;> simp [physicalPart,basis,z]
  rw [value]
  obtain ⟨k0,k1,p0,p1⟩ := endpoint_coordinates C hu
  change -2.218≤z 0 at k0;change z 0≤ -2.216 at k1
  change -0.693≤z 2 at p0;change z 2≤ -0.690 at p1
  have a : (2.216:ℝ)^3≤(-z 0)^3 := by gcongr; linarith
  have b : (-z 0)^3≤(2.218:ℝ)^3 := by gcongr <;> linarith
  have l : (2.216:ℝ)*0.690≤(-z 0)*(-z 2) := by gcongr <;> linarith
  have m : (-z 0)*(-z 2)≤(2.218:ℝ)*0.693 := by gcongr <;> linarith
  intro i;fin_cases i
  · change |-(z 0)^3/2-z 2-6.140|≤1/100;rw [abs_le];constructor <;> nlinarith
  · change |1+z 0*z 2-2.533|≤1/100;rw [abs_le];constructor <;> nlinarith
  · change |z 0-(-2.217)|≤1/100;rw [abs_le];constructor <;> linarith

def TwoColumns (u : Triple) : Prop := ∀(i : Fin 3) (j : Fin 2),
  |endpointColumn u (basis j.castSucc) i-reference i j.castSucc|≤1/100

theorem entry_bounds_of_two_columns {h : ℚ} (C : Chain h broadStart broadEnd (center 2+radius))
    {u : Triple} (hu : u∈box) (e : TwoColumns u) : EntryBounds u := by
  intro i j;fin_cases j
  · exact e i 0
  · exact e i 1
  · exact moving_time_column C hu i

#print axioms moving_time_column
#print axioms entry_bounds_of_two_columns
end ClosedSimilarity.AxisReturn.Sixfold.Tape
