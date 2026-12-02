import SolitonClassification.SixfoldBroadStep
import SolitonClassification.SixfoldTapeBounds

namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
noncomputable section
open Set SolitonClassification.Rotating SolitonClassification.Reflected
set_option backward.isDefEq.respectTransparency false

def angleTest (b : Box) (lo hi : ℚ) : Prop :=
  let a := (boxFn b 5).toRational mesh
  lo+17/2*broadStep ≤ a.center-a.radius ∧ a.center+a.radius+(17/2)*broadStep ≤ hi

instance (b : Box) (lo hi : ℚ) : Decidable (angleTest b lo hi) := by
  unfold angleTest
  infer_instance

structure AngleChain (lo hi : ℚ) (b c : Box) (duration : ℝ) : Prop where
  endpoint : ∀a, BoxContains b a → BoxContains c (Flow duration a)
  angles : ∀a, BoxContains b a → ∀t∈Icc 0 duration, Flow t a 5∈Icc (lo:ℝ) (hi:ℝ)

theorem AngleChain.single {lo hi : ℚ} {b c : Box}
    (state : Chain broadStep b c (broadStep:ℝ)) (test : angleTest b lo hi) :
    AngleChain lo hi b c (broadStep:ℝ) := by
  refine ⟨state.endpoint,?_⟩
  intro a ha t ht
  let z := (boxFn b 5).toRational mesh
  obtain ⟨lt,ut⟩ := test
  have l : ((lo+17/2*broadStep:ℚ):ℝ) ≤ ((z.center-z.radius:ℚ):ℝ) := Rat.cast_le.mpr lt
  have u : ((z.center+z.radius+17/2*broadStep:ℚ):ℝ) ≤ (hi:ℝ) := Rat.cast_le.mpr ut
  push_cast at l u
  have v := ha 5
  change |a 5 - (z.center:ℝ)| ≤ (z.radius:ℝ) at v
  have d := supportFlow_coordinate_displacement 1 (by norm_num) a t 5
  change |Flow t a 5 - a 5| ≤ (17/2)*|t| at d
  rw [abs_of_nonneg ht.1] at d
  constructor <;> linarith [(abs_le.mp d).1,(abs_le.mp d).2,(abs_le.mp v).1,(abs_le.mp v).2,ht.2]

theorem AngleChain.join {lo hi : ℚ} {b c d : Box} {s t : ℝ}
    (first : AngleChain lo hi b c s) (last : AngleChain lo hi c d t) :
    AngleChain lo hi b d (s+t) := by
  constructor
  · intro a ha; rw [flow_restart]; exact last.endpoint _ (first.endpoint a ha)
  · intro a ha u hu
    by_cases x : u≤s
    · exact first.angles _ ha _ ⟨hu.1,x⟩
    · have r := last.angles _ (first.endpoint _ ha) (u-s) ⟨by linarith,by linarith [hu.2]⟩
      simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r

theorem angle_after_prefix {lo hi : ℚ} {b c : Box} {s t : ℝ}
    (pre : ∀a, BoxContains broadStart a → BoxContains b (Flow s a))
    (arc : AngleChain lo hi b c t) {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc s (s+t)) :
    rotatingAngle (seed u) x∈Icc (lo:ℝ) (hi:ℝ) := by
  have r := arc.angles _ (pre _ (expanded_start hu)) (x-s) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  change Flow x (seed u) 5 ∈ _ 
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r

#print axioms AngleChain.single
#print axioms angle_after_prefix
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
