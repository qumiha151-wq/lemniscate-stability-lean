import Migration.AngularLocalFlow
import Migration.RestartMaterialRelabel

noncomputable section
open scoped ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow MaterialGauge

private theorem lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (s : ContDiff ℝ ((n:WithTop ℕ∞)+1) f) :
    ContDiff ℝ n (deriv f) := (contDiff_succ_iff_deriv.mp s).2.2

private theorem finite_geometry {γ : ℝ → ℂ} (s : ContDiff ℝ 5 γ) (reg : ∀u,deriv γ u≠0) :
    ContDiff ℝ 4 (tangent γ) ∧ ContDiff ℝ 3 (curvature γ) ∧ ContDiff ℝ 2 (curvatureGradient γ) := by
  have d := lower (n:=4) s
  have sp : ContDiff ℝ 4 (speed γ) := d.norm ℝ reg
  have inv := sp.inv (fun u => (speed_pos reg u).ne')
  have T : ContDiff ℝ 4 (tangent γ) := inv.smul d
  have k : ContDiff ℝ 3 (curvature γ) := (Complex.imCLM.contDiff.comp
    ((Complex.conjCLE.contDiff.comp (T.of_le (by decide))).mul (lower (n:=3) T))).div
    (sp.of_le (by decide)) (fun u => (speed_pos reg u).ne')
  exact ⟨T,k,(inv.of_le (by decide)).smul (lower (n:=2) k)⟩

private theorem cancel_speed (v g : ℝ) (vpos : 0<v) (gpos : 0<g) (a b : ℂ) :
    (conj a*(v • b)).im/(v*g)=(conj a*b).im/g := by
  rw [Complex.real_smul,mul_left_comm (conj a) (v:ℂ) b,←Complex.real_smul,Complex.smul_im,smul_eq_mul]
  field_simp [vpos.ne',gpos.ne']

/-- A fixed orientation-preserving change of labels preserves the physical
elastic force for the finite spatial regularity of the constructed motion. -/
theorem finite_relabel_force {γ : ℝ → ℂ} (s : ContDiff ℝ 5 γ) (reg : ∀u,deriv γ u≠0)
    {p : ℝ → ℝ} (dp : Differentiable ℝ p) (pos : ∀u,0<deriv p u) :
    tangent (γ ∘ p)=tangent γ ∘ p ∧ normal (γ ∘ p)=normal γ ∘ p ∧ force (γ ∘ p)=force γ ∘ p := by
  obtain ⟨sT,sk,sg⟩ := finite_geometry s reg
  have dg := s.differentiable (by decide)
  have T : tangent (γ ∘ p)=tangent γ ∘ p := relabel_arc dg dg dp pos
  have N : normal (γ ∘ p)=normal γ ∘ p := funext (fun u => congrArg (Complex.I*·) (congrFun T u))
  have k : curvature (γ ∘ p)=curvature γ ∘ p := by
    funext u
    have d := (((sT.differentiable (by decide) (p u)).hasDerivAt).scomp u (dp u).hasDerivAt).deriv
    change deriv (tangent γ ∘ p) u=deriv p u • deriv (tangent γ) (p u) at d
    simp only [Function.comp_apply,curvature,T,d,relabel_speed dg dp pos]
    exact cancel_speed _ _ (pos u) (speed_pos reg (p u)) _ _
  have g : curvatureGradient (γ ∘ p)=curvatureGradient γ ∘ p := by
    rw [curvatureGradient,k]
    exact relabel_arc dg (sk.differentiable (by decide)) dp pos
  have e := relabel_arc (γ:=γ) dg (sg.differentiable (by decide)) dp pos
  refine ⟨T,N,?_⟩
  funext u
  change arcDerivative (γ ∘ p) (curvatureGradient (γ ∘ p)) u+(curvature (γ ∘ p) u)^3/2=_
  rw [g,e,k]
  rfl

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.finite_relabel_force
