import SolitonClassification.AxisHalfCoordinateChain
import SolitonClassification.AxisReturnCertificate

noncomputable section
open Set SolitonClassification.Rotating SolitonClassification.Reflected
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape.HalfArc

theorem one_simple_crossing {k : ℝ → ℝ} {T a b : ℝ}
    (a0 : 0≤a) (ab : a≤b) (bT : b≤T)
    (pre : ∀s∈Icc 0 a,0<k s)
    (mid : ∀s∈Icc a b,∃v,HasDerivAt k v s ∧ v<0)
    (post : ∀s∈Icc b T,k s<0) :
    ∃t∈Ioo 0 T,k t=0 ∧ deriv k t<0 ∧ ∀s∈Icc 0 T,k s=0 → s=t := by
  have cont : ContinuousOn k (Icc a b) := fun s hs =>
    (mid s hs).choose_spec.1.continuousAt.continuousWithinAt
  have neg {s : ℝ} (hs : s∈Icc a b) : deriv k s<0 := by
    obtain ⟨v,d,hv⟩:=mid s hs
    rwa [d.deriv]
  have anti : StrictAntiOn k (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont
    exact fun s hs=>neg (interior_subset hs)
  have l:=pre a ⟨a0,le_rfl⟩
  have r:=post b ⟨le_rfl,bT⟩
  obtain ⟨t,ht,zt⟩:=intermediate_value_Icc' ab cont (show (0:ℝ)∈Icc (k b) (k a) from ⟨r.le,l.le⟩)
  have atLt : a<t := lt_of_le_of_ne ht.1 (by rintro rfl;linarith)
  have tLt : t<b := lt_of_le_of_ne ht.2 (by rintro rfl;linarith)
  refine ⟨t,⟨a0.trans_lt atLt,tLt.trans_le bT⟩,zt,neg ht,?_⟩
  intro s hs zs
  by_cases early : s≤a
  · have := pre s ⟨hs.1,early⟩;linarith
  by_cases late : b≤s
  · have := post s ⟨late,hs.2⟩;linarith
  exact anti.injOn ⟨le_of_not_ge early,le_of_not_ge late⟩ ht (zs.trans zt.symm)

/-- Three coordinate enclosures of the actual mesh force one simple inflection
on the half arc. The first and last control curvature, the middle controls k'/8. -/
theorem half_inflection_of_three_chains {u : Triple} {h : ℚ} {b0 b1 b2 b3 : Box}
    {A B C : ℝ} (init : BoxContains b0 (seed u))
    (pre : CoordinateChain h 0 (1/100) 10 b0 b1 A)
    (mid : CoordinateChain h 1 (-5) (-1/100) b1 b2 B)
    (post : CoordinateChain h 0 (-10) (-1/100) b2 b3 C)
    (ha : 0≤A) (hb : 0≤B) (lo : A+B≤u 2) (hi : u 2≤A+B+C) :
    ∃t∈Ioo 0 (u 2),rotatingK (seed u) t=0 ∧ deriv (rotatingK (seed u)) t<0 ∧
      ∀s∈Icc 0 (u 2),rotatingK (seed u) s=0 → s=t := by
  let a:=seed u
  have z0 : BoxContains b0 a := init
  have z1:=pre.state.endpoint a z0
  have z2:=(pre.state.join mid.state).endpoint a z0
  have full:=(pre.state.join mid.state).join post.state
  apply one_simple_crossing (a:=A) (b:=A+B) ha (by linarith) lo
  · intro s hs
    have d:=(pre.bounds a z0 s hs).1
    change (↑(1/100:ℚ):ℝ)≤rotatingK a s at d
    norm_num at d
    change 0<rotatingK a s
    linarith
  · intro s hs
    have d:=(mid.bounds (Flow A a) z1 (s-A) ⟨by linarith [hs.1],by linarith [hs.2]⟩).2
    rw [←flow_restart,show A+(s-A)=s by ring] at d
    have within : rotatingTrajectory a s∈outerTube := by
      apply outerTube_of_margin (full.margin a z0 s ⟨ha.trans hs.1,hs.2.trans (lo.trans hi)⟩)
      change ‖rotatingTrajectory a s-rotatingTrajectory a s‖≤1/100
      simp
    have deriv:=rotatingTrajectory_derivative a s
    rw [clippedField_eq within] at deriv
    refine ⟨rotatingV a s,hasDerivAt_pi.mp deriv 0,?_⟩
    change Flow s a 1≤(↑(-1/100:ℚ):ℝ) at d
    change 8*Flow s a 1<0
    norm_num at d
    linarith
  · intro s hs
    have d:=(post.bounds (Flow (A+B) a) z2 (s-(A+B))
      ⟨by linarith [hs.1],by linarith [hs.2]⟩).2
    rw [←flow_restart,show A+B+(s-(A+B))=s by ring] at d
    change rotatingK a s≤(↑(-1/100:ℚ):ℝ) at d
    change rotatingK a s<0
    norm_num at d
    linarith

end ClosedSimilarity.AxisReturn.Sixfold.Tape.HalfArc
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.HalfArc.half_inflection_of_three_chains
