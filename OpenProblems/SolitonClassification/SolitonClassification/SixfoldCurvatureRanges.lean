import SolitonClassification.SixfoldArcRange

namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
noncomputable section
open Set SolitonClassification.Rotating SolitonClassification.Reflected
set_option backward.isDefEq.respectTransparency false

def nodeTest (i : Fin 6) (speed lo hi : ℚ) (b : Box) : Prop :=
  let z := (boxFn b i).toRational mesh
  lo+speed*broadStep/2 ≤ z.center-z.radius ∧ z.center+z.radius+speed*broadStep/2 ≤ hi

instance (i : Fin 6) (speed lo hi : ℚ) (b : Box) : Decidable (nodeTest i speed lo hi b) := by
  unfold nodeTest
  infer_instance

private theorem node_near {i : Fin 6} {speed lo hi : ℚ} {b : Box}
    (test : nodeTest i speed lo hi b) {x y : ℝ} (hx : (boxFn b i).Contains mesh x)
    (dist : |y-x|≤(speed:ℝ)*(broadStep:ℝ)/2) : y∈Icc (lo:ℝ) (hi:ℝ) := by
  let z := (boxFn b i).toRational mesh
  obtain ⟨lt,ut⟩ := test
  have l : ((lo+speed*broadStep/2:ℚ):ℝ) ≤ ((z.center-z.radius:ℚ):ℝ) := Rat.cast_le.mpr lt
  have u : ((z.center+z.radius+speed*broadStep/2:ℚ):ℝ) ≤ (hi:ℝ) := Rat.cast_le.mpr ut
  push_cast at l u
  change |x - (z.center:ℝ)| ≤ (z.radius:ℝ) at hx
  constructor <;> linarith [(abs_le.mp dist).1,(abs_le.mp dist).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

structure CoordinateChain (i : Fin 6) (lo hi : ℚ) (b c : Box) (len : ℝ) : Prop where
  endpoint : ∀a, BoxContains b a → BoxContains c (Flow len a)
  bounds : ∀a, BoxContains b a → ∀s∈Icc 0 len, Flow s a i∈Icc (lo:ℝ) (hi:ℝ)

theorem CoordinateChain.single {i : Fin 6} {speed lo hi : ℚ} {b c : Box}
    (hs : coordinateSpeed i=(speed:ℝ)) (state : Chain broadStep b c (broadStep:ℝ))
    (left : nodeTest i speed lo hi b) (right : nodeTest i speed lo hi c) :
    CoordinateChain i lo hi b c (broadStep:ℝ) := by
  refine ⟨state.endpoint,?_⟩
  intro a ha s ht
  have hn : 0≤(speed:ℝ) := hs ▸ coordinateSpeed_nonneg i
  by_cases h : s≤(broadStep:ℝ)/2
  · apply node_near left (ha i)
    have d := supportFlow_coordinate_displacement 1 (by norm_num) a s i
    rw [hs,abs_of_nonneg ht.1] at d
    exact d.trans (by linarith [mul_le_mul_of_nonneg_left h hn])
  · apply node_near right (state.endpoint a ha i)
    have d := supportFlow_coordinate_displacement 1 (by norm_num) (Flow s a) ((broadStep:ℝ)-s) i
    change |Flow ((broadStep:ℝ)-s) (Flow s a) i-Flow s a i|≤coordinateSpeed i*|(broadStep:ℝ)-s| at d
    rw [← flow_restart,show s+((broadStep:ℝ)-s)=(broadStep:ℝ) by ring,hs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_sub_comm] at d
    exact d.trans (by linarith [mul_le_mul_of_nonneg_left (show (broadStep:ℝ)-s≤(broadStep:ℝ)/2 by linarith) hn])

theorem CoordinateChain.join {i : Fin 6} {lo hi : ℚ} {b c d : Box} {s t : ℝ}
    (first : CoordinateChain i lo hi b c s) (last : CoordinateChain i lo hi c d t) :
    CoordinateChain i lo hi b d (s+t) := by
  constructor
  · intro a ha; rw [flow_restart]; exact last.endpoint _ (first.endpoint a ha)
  · intro a ha u hu
    by_cases x : u≤s
    · exact first.bounds _ ha _ ⟨hu.1,x⟩
    · have r := last.bounds _ (first.endpoint _ ha) (u-s) ⟨by linarith,by linarith [hu.2]⟩
      simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r

#print axioms CoordinateChain.single
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
