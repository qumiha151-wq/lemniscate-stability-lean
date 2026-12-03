import SolitonClassification.AxisJointSteps

namespace ClosedSimilarity.AxisReturn.Sixfold.Tape.HalfArc
noncomputable section
open Set SolitonClassification.Rotating SolitonClassification.Reflected
set_option backward.isDefEq.respectTransparency false

def nodeTest (h : ℚ) (i : Fin 6) (speed lo hi : ℚ) (b : Box) : Prop :=
  let z := (boxFn b i).toRational mesh
  lo+speed*h/2 ≤ z.center-z.radius ∧ z.center+z.radius+speed*h/2 ≤ hi

instance (h : ℚ) (i : Fin 6) (speed lo hi : ℚ) (b : Box) : Decidable (nodeTest h i speed lo hi b) := by
  unfold nodeTest
  infer_instance

private theorem node_near {h : ℚ} {i : Fin 6} {speed lo hi : ℚ} {b : Box}
    (test : nodeTest h i speed lo hi b) {x y : ℝ} (hx : (boxFn b i).Contains mesh x)
    (dist : |y-x|≤(speed:ℝ)*(h:ℝ)/2) : y∈Icc (lo:ℝ) (hi:ℝ) := by
  let z := (boxFn b i).toRational mesh
  obtain ⟨lt,ut⟩ := test
  have l : ((lo+speed*h/2:ℚ):ℝ) ≤ ((z.center-z.radius:ℚ):ℝ) := Rat.cast_le.mpr lt
  have u : ((z.center+z.radius+speed*h/2:ℚ):ℝ) ≤ (hi:ℝ) := Rat.cast_le.mpr ut
  push_cast at l u
  change |x - (z.center:ℝ)| ≤ (z.radius:ℝ) at hx
  constructor <;> linarith [(abs_le.mp dist).1,(abs_le.mp dist).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

structure CoordinateChain (h : ℚ) (i : Fin 6) (lo hi : ℚ) (b c : Box) (len : ℝ) : Prop where
  state : Chain h b c len
  bounds : ∀a, BoxContains b a → ∀s∈Icc 0 len, Flow s a i∈Icc (lo:ℝ) (hi:ℝ)

theorem CoordinateChain.single {h : ℚ} {i : Fin 6} {speed lo hi : ℚ} {b c : Box}
    (hs : coordinateSpeed i=(speed:ℝ)) (state : Chain h b c (h:ℝ))
    (left : nodeTest h i speed lo hi b) (right : nodeTest h i speed lo hi c) :
    CoordinateChain h i lo hi b c (h:ℝ) := by
  refine ⟨state,?_⟩
  intro a ha s ht
  have hn : 0≤(speed:ℝ) := hs ▸ coordinateSpeed_nonneg i
  by_cases side : s≤(h:ℝ)/2
  · apply node_near left (ha i)
    have d := supportFlow_coordinate_displacement 1 (by norm_num) a s i
    rw [hs,abs_of_nonneg ht.1] at d
    exact d.trans (by linarith [mul_le_mul_of_nonneg_left side hn])
  · apply node_near right (state.endpoint a ha i)
    have d := supportFlow_coordinate_displacement 1 (by norm_num) (Flow s a) ((h:ℝ)-s) i
    change |Flow ((h:ℝ)-s) (Flow s a) i-Flow s a i|≤coordinateSpeed i*|(h:ℝ)-s| at d
    rw [← flow_restart,show s+((h:ℝ)-s)=(h:ℝ) by ring,hs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_sub_comm] at d
    exact d.trans (by linarith [mul_le_mul_of_nonneg_left (show (h:ℝ)-s≤(h:ℝ)/2 by linarith) hn])

theorem CoordinateChain.join {h : ℚ} {i : Fin 6} {lo hi : ℚ} {b c d : Box} {s t : ℝ}
    (first : CoordinateChain h i lo hi b c s) (last : CoordinateChain h i lo hi c d t) :
    CoordinateChain h i lo hi b d (s+t) := by
  constructor
  · exact first.state.join last.state
  · intro a ha u hu
    by_cases x : u≤s
    · exact first.bounds _ ha _ ⟨hu.1,x⟩
    · have r := last.bounds _ (first.state.endpoint _ ha) (u-s) ⟨by linarith,by linarith [hu.2]⟩
      simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r

#print axioms CoordinateChain.single
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape.HalfArc
