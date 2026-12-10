import Migration.RestartGaugeShift

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialGauge
open Flow

/-- An increasing spatial label map of degree one. Its derivative and
spatial period can depend on the physical parameter and on time. -/
structure LabelMap {J:Set ℝ} (D:SmoothPeriodicImmersion J) where
  period : ℝ
  period_pos : 0<period
  q : ℝ→ℝ→ℝ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry q) (J ×ˢ (univ:Set ℝ))
  degreeOne : ∀t∈J,∀x,q t (x+period)=q t x+D.period
  positive : ∀t∈J,∀x,0<deriv (q t) x

private theorem chain {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g:ℝ→E} {q:ℝ→ℝ} (dg:Differentiable ℝ g) (dq:Differentiable ℝ q) (x:ℝ) :
    deriv (g ∘ q) x=deriv q x • deriv g (q x) := ((dg _).hasDerivAt.scomp x (dq x).hasDerivAt).deriv

theorem relabel_speed {γ:ℝ→ℂ} {q:ℝ→ℝ} (dg:Differentiable ℝ γ)
    (dq:Differentiable ℝ q) (pos:∀x,0<deriv q x) (x:ℝ) :
    speed (γ ∘ q) x=deriv q x*speed γ (q x) := by
  rw [speed,chain dg dq,norm_smul,Real.norm_eq_abs,abs_of_pos (pos x)]
  rfl

theorem relabel_arc {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ:ℝ→ℂ} {f:ℝ→E} {q:ℝ→ℝ} (dg:Differentiable ℝ γ) (df:Differentiable ℝ f)
    (dq:Differentiable ℝ q) (pos:∀x,0<deriv q x) :
    arcDerivative (γ ∘ q) (f ∘ q)=(arcDerivative γ f) ∘ q := by
  funext x
  change (speed (γ ∘ q) x)⁻¹ • deriv (f ∘ q) x=(speed γ (q x))⁻¹ • deriv f (q x)
  rw [relabel_speed dg dq pos,chain df dq,smul_smul]
  congr 1
  field_simp [(pos x).ne']

namespace LabelMap
variable {J:Set ℝ} {D:SmoothPeriodicImmersion J} (Q:LabelMap D)

def reparam : SmoothPeriodicImmersion J where
  time_open:=D.time_open
  period:=Q.period
  period_pos:=Q.period_pos
  position:=fun t x=>D.position t (Q.q t x)
  joint_smooth:=D.joint_smooth.comp (contDiffOn_fst.prodMk Q.smooth) (fun z hz=>⟨hz.1,mem_univ _⟩)
  periodic:=fun t ht x=>by
    change D.position t (Q.q t (x+Q.period))=D.position t (Q.q t x)
    rw [Q.degreeOne t ht x,D.periodic t ht]
  immersion:=by
    intro t ht x
    change deriv (D.position t ∘ Q.q t) x≠0
    rw [chain ((D.position_slice_smooth ht).differentiable (by simp))
      ((joint_smooth_space_slice Q.smooth ht).differentiable (by simp))]
    exact smul_ne_zero (Q.positive _ ht _).ne' (D.immersion _ ht _)

theorem tangent_eq {t:ℝ} (ht:t∈J) : tangent (Q.reparam.position t)=tangent (D.position t) ∘ Q.q t := by
  have dg: Differentiable ℝ (D.position t):=(D.position_slice_smooth ht).differentiable (by simp)
  exact relabel_arc dg dg ((joint_smooth_space_slice Q.smooth ht).differentiable (by simp)) (Q.positive t ht)

theorem curvature_eq {t:ℝ} (ht:t∈J) : curvature (Q.reparam.position t)=curvature (D.position t) ∘ Q.q t := by
  have arc:=relabel_arc ((D.position_slice_smooth ht).differentiable (by simp))
    ((tangent_smooth (D.position_slice_smooth ht) (D.immersion t ht)).differentiable (by simp))
    ((joint_smooth_space_slice Q.smooth ht).differentiable (by simp)) (Q.positive t ht)
  funext x
  rw [curvature_eq_inner_arcDerivative (Q.reparam.position_slice_smooth ht) (Q.reparam.immersion t ht)]
  change _=curvature (D.position t) (Q.q t x)
  rw [curvature_eq_inner_arcDerivative (D.position_slice_smooth ht) (D.immersion t ht),normal,normal,Q.tangent_eq ht]
  exact congrArg (fun v=>inner ℝ v (Complex.I*tangent (D.position t) (Q.q t x))) (congrFun arc x)

theorem force_eq {t:ℝ} (ht:t∈J) : force (Q.reparam.position t)=force (D.position t) ∘ Q.q t := by
  have dg: Differentiable ℝ (D.position t):=(D.position_slice_smooth ht).differentiable (by simp)
  have dq: Differentiable ℝ (Q.q t):=(joint_smooth_space_slice Q.smooth ht).differentiable (by simp)
  have grad:curvatureGradient (Q.reparam.position t)=curvatureGradient (D.position t) ∘ Q.q t := by
    rw [curvatureGradient,Q.curvature_eq ht]
    exact relabel_arc dg ((curvature_smooth (D.position_slice_smooth ht) (D.immersion t ht)).differentiable
      (by simp)) dq (Q.positive t ht)
  have second:=relabel_arc dg ((curvatureGradient_smooth (D.position_slice_smooth ht) (D.immersion t ht)).differentiable
    (by simp)) dq (Q.positive t ht)
  funext x
  change arcDerivative (Q.reparam.position t) (curvatureGradient (Q.reparam.position t)) x+
    (curvature (Q.reparam.position t) x)^3/2=_
  rw [grad,Q.curvature_eq ht]
  exact congrArg (fun v=>v+(curvature (D.position t) (Q.q t x))^3/2) (congrFun second x)

end LabelMap
end MigrationGeometry.RestartDuhamel.MaterialGauge
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.LabelMap.force_eq
