import LengthGrowth.ActualFlow.RotationalCell
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set MeasureTheory Function
open scoped ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow
namespace RotationShift

def act (q : ℂ) (d : ℝ) (γ : ℝ→ℂ) (u : ℝ) := q*γ (u+d)

theorem jets (q : ℂ) (d : ℝ) (γ : ℝ→ℂ) (j : ℕ) (u : ℝ) :
    iteratedDeriv j (act q d γ) u=q*iteratedDeriv j γ (u+d) := by
  change iteratedDeriv j (fun s=>q • γ (s+d)) u=_
  rw [iteratedDeriv_fun_const_smul_field,iteratedDeriv_comp_add_const]
  rfl

theorem first (q : ℂ) (d : ℝ) (γ : ℝ→ℂ) (u : ℝ) :
    deriv (act q d γ) u=q*deriv γ (u+d) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using jets q d γ 1 u

theorem isometry_speed {q : ℂ} (hq : ‖q‖=1) (d : ℝ) (γ : ℝ→ℂ) (u : ℝ) :
    speed (act q d γ) u=speed γ (u+d) := by simp only [speed,first,norm_mul,hq,one_mul]

theorem regular {q : ℂ} (hq : ‖q‖=1) (d : ℝ) {γ : ℝ→ℂ} (reg : ∀s,deriv γ s≠0) (u : ℝ) :
    deriv (act q d γ) u≠0 := by
  rw [first]
  exact mul_ne_zero (fun eq=>by simp [eq] at hq) (reg _)

theorem smooth (q : ℂ) (d : ℝ) {γ : ℝ→ℂ} (hc : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (act q d γ) := contDiff_const.mul (hc.comp (contDiff_id.add contDiff_const))

theorem isometry_curvature {q : ℂ} (hq : ‖q‖=1) (d : ℝ) {γ : ℝ→ℂ}
    (hc : ContDiff ℝ ∞ γ) (reg : ∀s,deriv γ s≠0) (u : ℝ) :
    curvature (act q d γ) u=curvature γ (u+d) := by
  rw [curvature_eq_two_jet (smooth q d hc) (regular hq d reg),curvature_eq_two_jet hc reg,
    isometry_speed hq]
  have second : positionJet2 (act q d γ) u=q*positionJet2 γ (u+d) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,positionJet2,positionJet1] using jets q d γ 2 u
  have first' : positionJet1 (act q d γ) u=q*positionJet1 γ (u+d) := first q d γ u
  have unit : conj q*q=1 := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hq];norm_num
  simp only [jetDet,determinant,first',second,map_mul]
  rw [show conj q * conj (positionJet1 γ (u+d)) * (q*positionJet2 γ (u+d))=
    (conj q*q)*(conj (positionJet1 γ (u+d))*positionJet2 γ (u+d)) by ring,unit,one_mul]

theorem isometry_force {q : ℂ} (hq : ‖q‖=1) (d : ℝ) {γ : ℝ→ℂ}
    (hc : ContDiff ℝ ∞ γ) (reg : ∀s,deriv γ s≠0) (u : ℝ) :
    force (act q d γ) u=force γ (u+d) := by
  have k := funext (isometry_curvature hq d hc reg)
  have g : curvatureGradient (act q d γ)=(fun s=>curvatureGradient γ (s+d)) := by
    funext s
    rw [curvatureGradient,arcDerivative,k,deriv_comp_add_const,isometry_speed hq];rfl
  rw [force,curvatureSecond,arcDerivative,g,deriv_comp_add_const,isometry_speed hq,k]
  rfl

theorem isometry_normal {q : ℂ} (hq : ‖q‖=1) (d : ℝ) (γ : ℝ→ℂ) (u : ℝ) :
    normal (act q d γ) u=q*normal γ (u+d) := by
  simp only [normal,tangent,arcDerivative,first,isometry_speed hq,Complex.real_smul]
  ring

end RotationShift
namespace ForwardImmersion
open RotationShift

/-- A rotation about the coordinate origin and a translation of the material label. -/
def rotationShift (c : ForwardImmersion) {q : ℂ} (hq : ‖q‖=1) (d : ℝ) : ForwardImmersion where
  period := c.period
  period_pos := c.period_pos
  position := fun t=>act q d (c.position t)
  periodic := fun t ht u=>by
    change q*c.position t ((u+c.period)+d)=q*c.position t (u+d)
    rw [show u+c.period+d=u+d+c.period by ring,c.periodic t ht]
  initial_smooth := RotationShift.smooth q d c.initial_smooth
  interior_joint_smooth := by
    let f:=fun z : ℝ×ℝ => (z.1,z.2+d)
    have h : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
    exact contDiffOn_const.mul (c.interior_joint_smooth.comp h.contDiffOn
      (fun z hz=>⟨hz.1,mem_univ _⟩))
  immersion := fun t ht=>RotationShift.regular hq d (c.immersion t ht)
  spatial_jets_continuous := by
    intro j hj
    let f:=fun z : ℝ×ℝ => (z.1,z.2+d)
    have h : Continuous f := continuous_fst.prodMk (continuous_snd.add continuous_const)
    simpa only [RotationShift.jets,Function.comp_def,Pi.mul_def,f] using
      (continuousOn_const (c:=q)).mul ((c.spatial_jets_continuous j hj).comp h.continuousOn
        (fun z hz=>⟨hz.1,mem_univ _⟩))

theorem rotationShift_isNormalFEF (c : ForwardImmersion) (hf : c.IsNormalFEF) {q : ℂ}
    (hq : ‖q‖=1) (d : ℝ) : (c.rotationShift hq d).IsNormalFEF := by
  intro t ht u
  change HasDerivAt (fun s=>q*c.position s (u+d))
    (-(force (act q d (c.position t)) u:ℂ)*normal (act q d (c.position t)) u) t
  rw [isometry_force hq d (c.position_slice_smooth ht.le) (c.immersion t ht.le),isometry_normal hq]
  apply ((hf t ht (u+d)).const_smul q).congr_deriv
  change q*(_*_)=_;ring

/-- Joint smoothness through the initial time, as in the classical Cauchy problem. -/
def SmoothUpToInitial (c : ForwardImmersion) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => c.position z.1 z.2) (Ici 0 ×ˢ (univ : Set ℝ))

theorem rotationShift_smoothUpToInitial (c : ForwardImmersion) (hc : c.SmoothUpToInitial)
    {q : ℂ} (hq : ‖q‖=1) (d : ℝ) : (c.rotationShift hq d).SmoothUpToInitial := by
  let f:=fun z : ℝ×ℝ => (z.1,z.2+d)
  have h : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  exact contDiffOn_const.mul (hc.comp h.contDiffOn (fun z hz=>⟨hz.1,mem_univ _⟩))

/-- The external, parametrized smooth uniqueness theorem needed by this result. -/
def UniqueNormalEvolution (c : ForwardImmersion) : Prop :=
  ∀ w : ForwardImmersion, w.SmoothUpToInitial → w.period=c.period → w.IsNormalFEF →
    w.position 0=c.position 0 → ∀t,0≤t → w.position t=c.position t

theorem quarter_length_of_initial_rotation (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (hc : c.SmoothUpToInitial) (unique : c.UniqueNormalEvolution)
    {n : ℕ} (hn : 0<(n:ℝ)) {q : ℂ} (hq : ‖q‖=1)
    (initialRotation : ∀u,q*c.position 0 (u+c.period/n)=c.position 0 u)
    {p : ℝ} (hp : 0<p)
    (gap : |materialSignedCurvature (c.position 0) c.period/n|<p*(1-p/Real.sqrt 24))
    (initial : 2*c.normalizedProduct 0≤(n:ℝ)^2*p^2) : c.HasQuarterLengthBound := by
  apply c.quarter_length_of_rotational_cells hf hn _ hp gap initial
  intro t ht
  let g:=c.regularPositionAt ht
  let d:=c.period/n
  have eq : RotationShift.act q d g.position=g.position :=
    unique (c.rotationShift hq d) (c.rotationShift_smoothUpToInitial hc hq d) rfl
      (c.rotationShift_isNormalFEF hf hq d) (funext initialRotation) t ht
  have sp : Periodic (speed g.position) d := fun u=>by
    have hh:=isometry_speed hq d g.position u;rw [eq] at hh;exact hh.symm
  have kp : Periodic (curvature g.position) d := fun u=>by
    have hh:=isometry_curvature hq d g.smooth g.regular u;rw [eq] at hh;exact hh.symm
  have cv:=(speed_smooth g.smooth g.regular).continuous
  have whole:=sp.intervalIntegral_add_zsmul_eq (n:ℤ) 0 (fun s t=>cv.intervalIntegrable s t)
  simp only [zsmul_eq_mul,Int.cast_natCast,zero_add] at whole
  have pd : (n:ℝ)*d=g.period := by dsimp only [d];change _=c.period;field_simp
  rw [pd] at whole
  have cell : (∫s in 0..d,speed g.position s)=g.length/n := by
    apply (eq_div_iff hn.ne').2
    change _=(∫s in 0..g.period,speed g.position s)
    rw [whole,mul_comm]
  have ar (u : ℝ) : g.arclength (u+d)=g.arclength u+g.length/n := by
    have tr:=sp.intervalIntegral_add_eq_add 0 u (fun s t=>cv.intervalIntegrable s t)
    simpa only [zero_add,cell,PeriodicRegularPosition.arclength] using tr
  intro s
  change g.closedFrenetCurve.curvature (s+g.length/n)=g.closedFrenetCurve.curvature s
  rw [g.closedFrenetCurve_curvature,g.closedFrenetCurve_curvature]
  have inv:=g.arclength_inverse_right (g.arclengthInverse s+d)
  rw [ar,g.arclength_inverse_left] at inv
  rw [inv,kp]

end ForwardImmersion
end LengthGrowth.ActualFlow

#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_initial_rotation
