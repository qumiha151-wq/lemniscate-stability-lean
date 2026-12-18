import SolitonClassification.Third.Normalization

/-! # Uniform recognition near each limiting return -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

def quartic (r a : ℝ) (p : Signature) (t : ℝ) :=
  ImageRigidity.form (HillReturn.Curve.rotate a ((model r p).position t))

theorem mark_action (a : m.Anchored) :
    action m.signature=m.curve.period*(∫ t in (0:ℝ)..m.curve.period,m.curve.positionCurvature t^2) := by
  rw [action,from_anchor a,m.curve.positionCurvature_eq]
  rfl

theorem exact_quartic (h : p∈returns) (u : action p=36*Real.pi)
    (pos : 0<r) (k : r^4=15/8) : ∃ a,∀ t,quartic r a p t=0 := by
  obtain ⟨m,b,rfl⟩ := realizes h.1 h.2
  have g := m.fits
  rw [b.scale] at g
  rw [mark_action b] at u
  rcases Minimum.first_two_levels m.curve g with j|⟨_,z,_,e⟩|j
  · exact (Minimum.separation.ne (j.1.symm.trans u)).elim
  · rw [div_one,div_one] at e
    obtain ⟨a,t⟩ := standard_form pos k e
    have x : dx m.signature=m.vx := by simp [dx,Marked.signature,z]
    have y : dy m.signature=m.vy := by simp [dy,Marked.signature,z]
    refine ⟨a,fun s => ?_⟩
    simp only [quartic,HillReturn.Curve.position,model,from_anchor b,Marked.physical,x,y]
    simpa only [sub_neg_eq_add] using t (r*s)
  · exact (j.ne u.symm).elim

theorem test_continuous (r a : ℝ) :
    Continuous (fun y : Signature × ℝ => quartic r a y.1 y.2) := by
  have h : Continuous (fun y : Signature × ℝ => route y.1 (r*y.2)) :=
    route_analytic.continuous.comp (continuous_fst.prodMk (continuous_snd.const_mul r))
  have x : Continuous dx := by
    unfold dx
    fun_prop (disch := intro p;positivity)
  have y : Continuous dy := by
    unfold dy
    fun_prop (disch := intro p;positivity)
  unfold quartic ImageRigidity.form HillReturn.Curve.rotate HillReturn.Curve.position
  dsimp only [model]
  fun_prop

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

theorem quartic_near {a d : ℝ} (h : ∀ t,quartic r a p t=0) (k : 0<d)
    (pos : 0<r) : ∀ᶠ q in 𝓝 p,q∈returns → ImageRigidity.smallQuartic (model r q) d := by
  have v : ∀ᶠ q in 𝓝 p,∀ t∈Icc (0:ℝ) (p 0/r+1),|quartic r a q t|<d := by
    apply tube isCompact_Icc
    intro t _
    rw [←nhds_prod_eq]
    have b : |quartic r a p t|<d := by rw [h,abs_zero];exact k
    exact ((test_continuous r a).abs.continuousAt (x:=(p,t))).eventually (gt_mem_nhds b)
  have l : ∀ᶠ q in 𝓝 p,q 0/r < p 0/r+1 :=
    ((show Continuous (fun q : Signature => q 0) from continuous_apply _).div_const r).continuousAt.eventually
      (gt_mem_nhds (lt_add_one (p 0/r)))
  filter_upwards [v,l] with q i j₀ b
  refine ⟨a,fun s => ?_⟩
  have j := div_pos b.1 pos
  obtain ⟨t,m,e⟩ := (model_period b pos).exists_mem_Ico₀ j s
  have w := i t ⟨m.1,m.2.le.trans j₀.le⟩
  unfold quartic at w
  rw [e]
  exact w.le

theorem rigid_near (h : p∈returns) (u : action p=36*Real.pi)
    (pos : 0<r) (k : r^4=15/8) : ∀ᶠ q in 𝓝 p,q∈returns → rigid r q := by
  obtain ⟨a,b⟩ := exact_quartic h u pos k
  obtain ⟨_,_,d,j,i⟩ := ImageRigidity.image_rigidity
  filter_upwards [quartic_near b j pos] with q w e
  obtain ⟨_,g,f⟩ := i (model_profile e pos k) (model_closes e pos)
  exact ⟨f (g.mp (w e)),g.mp (w e)⟩

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

open Real

theorem rigid_level (h : p∈returns) (u : action p=36*π) :
    ∀ᶠ q in 𝓝 p,q∈returns → action q=36*π := by
  let r := √(√(15/8))
  have pos : 0<r := by unfold r; positivity
  have k : r^4=15/8 := by
    rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
  have j := rigid_near h u pos k
  filter_upwards [j,action_locally_fixed h pos k (j.self_of_nhds h)] with q m v e
  exact (v e (m e)).trans u

def attained : Set ℝ := {x | ∃ C,Images.SelfSimilar C ∧ bendingAction C=x}

theorem attained_eq : attained=Minimum.all_levels := by
  ext x
  constructor
  · rintro ⟨C,h,e⟩
    obtain ⟨a,b,u,v,k⟩ := (Images.three_criteria C).2.2.mpr h
    refine ⟨C,a,b,u,v,k,?_⟩
    rw [Turning.Physical.bending,C.positionCurvature_eq]
    exact e
  · rintro ⟨C,a,b,u,v,k,e⟩
    rw [Turning.Physical.bending,C.positionCurvature_eq] at e
    exact ⟨C,(Images.three_criteria C).2.2.mp ⟨a,b,u,v,k⟩,e⟩

theorem attained_return (h : p∈returns) : action p ∈ attained := by
  obtain ⟨m,a,rfl⟩ := realizes h.1 h.2
  exact ⟨m.curve,Images.marked_flow m,
    (action_intrinsic h ((normalized_iff a).mpr (Similar.refl m))).symm⟩

end ClosedSimilarity.Third

#print axioms ClosedSimilarity.Third.exact_quartic
#print axioms ClosedSimilarity.Third.test_continuous
#print axioms ClosedSimilarity.Third.quartic_near
#print axioms ClosedSimilarity.Third.rigid_near
#print axioms ClosedSimilarity.Third.rigid_level
#print axioms ClosedSimilarity.Third.attained_eq
#print axioms ClosedSimilarity.Third.attained_return
