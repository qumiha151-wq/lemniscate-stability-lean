import SolitonClassification.ReflectedPureNormal

/-! A symmetric initial jet and an actual axis return close the normal elastic flow. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn
open Set SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
set_option backward.isDefEq.respectTransparency false

def start (k d : ℝ) : State := ![k,0,-d,0,0,0]
def flip (z : State) : State := ![z 0,-z 1,z 2,-z 3,-z 4,-z 5]

private theorem clip_odd (r x : ℝ) (hr : 0≤r) : clipScalar r (-x) = -clipScalar r x := by
  unfold clipScalar
  simp only [min_def,max_def]
  split_ifs <;> linarith

private theorem flip_field (z : State) : clippedField (flip z) = -flip (clippedField z) := by
  have cf : clipState (flip z)=flip (clipState z) := by
    ext i
    fin_cases i <;> simp [flip,clipState,clippingRadius] <;> apply clip_odd <;> norm_num
  unfold clippedField
  rw [cf]
  ext i
  fin_cases i <;> simp [flip,SolitonClassification.Rotating.field]

theorem symmetric_trajectory (k d s : ℝ) :
    rotatingTrajectory (start k d) (-s) = flip (rotatingTrajectory (start k d) s) := by
  let a := start k d
  have hf (t : ℝ) : HasDerivAt (fun u => rotatingTrajectory a (-u))
      (-(clippedField (rotatingTrajectory a (-t)))) t := by
    simpa only [Function.comp_def,neg_one_smul] using
      (rotatingTrajectory_derivative a (-t)).scomp t (hasDerivAt_neg t)
  have h (t : ℝ) : HasDerivAt (fun u => flip (rotatingTrajectory a (-u)))
      (clippedField (flip (rotatingTrajectory a (-t)))) t := by
    rw [flip_field]
    have H := hasDerivAt_pi.mp (hf t)
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [flip] using H 0
    · simpa [flip,Pi.neg_def] using (H 1).neg
    · simpa [flip] using H 2
    · simpa [flip,Pi.neg_def] using (H 3).neg
    · simpa [flip,Pi.neg_def] using (H 4).neg
    · simpa [flip,Pi.neg_def] using (H 5).neg
  have h0 : flip (rotatingTrajectory a (-(0:ℝ)))=a := by
    ext i; fin_cases i <;> simp [a,start,flip,rotatingTrajectory_zero]
  have uniq := supportFlow_unique 1 (by norm_num)
    (x:=fun u => flip (rotatingTrajectory a (-u))) (a:=a)
    h0 (fun t => by simpa only [signedClippedField,one_smul] using h t)
  simpa [rotatingTrajectory] using (congrFun uniq (-s)).symm

/-- `m` reflected pairs close when their accumulated turning equals `n` full turns. -/
theorem axis_return_evolution {k d T : ℝ} {m : ℕ} {n : ℤ}
    (hT : 0<T) (hm : 0<m)
    (tube : ∀ s∈Icc 0 T, rotatingTrajectory (start k d) s∈outerTube)
    (hv : rotatingTrajectory (start k d) T 1=0)
    (hq : rotatingTrajectory (start k d) T 3=0)
    (ha : (m:ℝ)*(2*rotatingTrajectory (start k d) T 5)=(n:ℝ)*(2*Real.pi)) :
    IsClosedRotatingProfile (start k d) ((m:ℝ)*(2*T)) ∧
    (∫ s in 0..((m:ℝ)*(2*T)), rotatingK (start k d) s)=(n:ℝ)*(2*Real.pi) ∧
    ∃ X Y : ℝ → ℝ → ℝ, IsPureNormalElasticEvolution ((m:ℝ)*(2*T)) X Y ∧
      (∀ s,X 0 s=rotatingX (start k d) s ∧ Y 0 s=rotatingY (start k d) s) ∧
      (∀ t,(∫s in 0..((m:ℝ)*(2*T)),curveSpeed (X t) (Y t) s)=dilationScale t*((m:ℝ)*(2*T))) := by
  let a := start k d
  let x := rotatingTrajectory a
  have ht : ∀ s∈Icc (-T) T,x s∈outerTube := by
    intro s hs
    by_cases h : 0≤s
    · exact tube s ⟨h,hs.2⟩
    · change rotatingTrajectory (start k d) s∈outerTube
      rw [show s= -(-s) by ring,symmetric_trajectory]
      simpa [outerTube,flip] using tube (-s) ⟨by linarith,by linarith [hs.1]⟩
  have hb : x T 4=0 := rotatingTrajectory_parameter_constant a T
  have he : x T=x (-T)+angleVector (2*x T 5) := by
    rw [show x (-T)=flip (x T) from symmetric_trajectory k d T]
    change x T 1=0 at hv
    change x T 3=0 at hq
    ext i; fin_cases i <;> simp [angleVector,flip,hb,hv,hq]
    ring
  have hp := closed_rotating_profile_of_endpoint hT he ht m hm n ha
  exact ⟨hp,rotating_total_curvature hT he ht m n ha,normalX _ _ hp,normalY _ _ hp,
    normalEvolution_is_pure_normal _ _ hp,fun s => ⟨normalX_initial _ _ hp s,normalY_initial _ _ hp s⟩,
    normal_length _ _ hp⟩

/-- The two zeros and their opposite signed derivatives belong to the very same shot. -/
theorem two_inflections_of_half {k d T u : ℝ} (hu : u∈Ioo 0 T)
    (half : ∀ s∈Icc 0 T,rotatingK (start k d) s=0 ↔ s=u)
    (simple : rotatingTrajectory (start k d) u 1 ≠ 0) :
    (∀ s∈Ico (-T) T, rotatingK (start k d) s=0 ↔ s= -u ∨ s=u) ∧
      rotatingTrajectory (start k d) (-u) 1 = -rotatingTrajectory (start k d) u 1 ∧
      rotatingTrajectory (start k d) (-u) 1 ≠ 0 := by
  have even (s : ℝ) : rotatingK (start k d) (-s)=rotatingK (start k d) s := by
    exact congrFun (symmetric_trajectory k d s) 0
  have odd : rotatingTrajectory (start k d) (-u) 1 = -rotatingTrajectory (start k d) u 1 :=
    congrFun (symmetric_trajectory k d u) 1
  refine ⟨?_,odd,by simpa [odd] using simple⟩
  intro s hs
  by_cases h : 0≤s
  · rw [half s ⟨h,hs.2.le⟩]; constructor
    · exact Or.inr
    · rintro (e|e)
      · linarith [hu.1]
      · exact e
  · rw [← even s,half (-s) ⟨by linarith,by linarith [hs.1]⟩]
    constructor
    · intro e;left;linarith
    · rintro (e|e) <;> linarith [hu.1]

#print axioms axis_return_evolution
#print axioms two_inflections_of_half
end ClosedSimilarity.AxisReturn
