import SolitonClassification.SmoothAnchorRecognition
import SolitonClassification.NoClosedTranslators

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

theorem position_law_of_scalar (c : ClosedUnitFrenetCurve) (hk : ContDiff ℝ ∞ c.k)
    {a b : ℝ} (nz : ∃s,c.k s≠0) (law : ScalarEquation c.k a b) :
    ∃vx vy : ℝ,∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s := by
  obtain ⟨H,_,hd,hnum⟩:=exists_smooth_support_of_scalar_equation hk law nz
  let F:=force c.k
  have dF (s : ℝ) : HasDerivAt F (c.k s*H s-b) s := by
    apply ((force_smooth hk).differentiable (by simp) s).hasDerivAt.congr_deriv
    exact eq_sub_of_add_eq (hnum s)
  let Z:=fun s=>F s+a*c.normalSupport s+b*c.tangentSupport s
  let J:=fun s=>H s-a*c.tangentSupport s+b*c.normalSupport s
  have dZ (s : ℝ) : HasDerivAt Z (c.k s*J s) s := by
    apply (((dF s).add ((c.normalSupport_hasDerivAt s).const_mul a)).add
      ((c.tangentSupport_hasDerivAt s).const_mul b)).congr_deriv
    dsimp only [J]
    ring
  have dJ (s : ℝ) : HasDerivAt J (-c.k s*Z s) s := by
    apply (((hd s).sub ((c.tangentSupport_hasDerivAt s).const_mul a)).add
      ((c.normalSupport_hasDerivAt s).const_mul b)).congr_deriv
    dsimp only [Z,F]
    ring
  let U:=fun s=>Z s*c.ty s+J s*c.tx s
  let V:=fun s=>J s*c.ty s-Z s*c.tx s
  have dU (s : ℝ) : HasDerivAt U 0 s := by
    apply (((dZ s).mul (c.dty s)).add ((dJ s).mul (c.dtx s))).congr_deriv
    ring
  have dV (s : ℝ) : HasDerivAt V 0 s := by
    apply (((dJ s).mul (c.dty s)).sub ((dZ s).mul (c.dtx s))).congr_deriv
    ring
  have const {G : ℝ→ℝ} (dG : ∀s,HasDerivAt G 0 s) (s : ℝ) : G s=G 0 :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun t _=>(dG t).differentiableAt.differentiableWithinAt) (fun t _=>(dG t).deriv)
      (mem_univ s) (mem_univ 0)
  refine ⟨U 0,V 0,?_⟩
  intro s
  rw [←const dU s,←const dV s]
  have ek : deriv c.k=c.v := funext fun t=>(c.dk t).deriv
  have ef : c.force s=F s := by simp only [F,force,ClosedUnitFrenetCurve.force,ek,(c.dv s).deriv]
  rw [c.positionForce_eq,ef]
  have value : U s*c.ty s-V s*c.tx s=Z s := by
    dsimp only [U,V]
    linear_combination Z s*(c.unit s)
  dsimp only [Z] at value
  linarith only [value]

/-- On a genuinely closed curve, the zero-rate degeneracy of the scalar
equation would produce a constant translational velocity in the plane. -/
theorem not_zero_scalar_fit (c : ClosedUnitFrenetCurve) (hk : ContDiff ℝ ∞ c.k)
    (nz : ∃s,c.k s≠0) : ¬ScalarEquation c.k 0 0 := by
  intro law
  obtain ⟨vx,vy,eqn⟩:=position_law_of_scalar c hk nz law
  exact c.no_closed_translator_position_force vx vy (fun s=>by simpa using eqn s)

/-- If a pair of real coefficients fits the scalar equation along the
curvature of a closed curve, its dilation is necessarily strictly positive. -/
theorem positive_of_closed_scalar_fit (c : ClosedUnitFrenetCurve) (hk : ContDiff ℝ ∞ c.k)
    {a b : ℝ} (nz : ∃s,c.k s≠0) (law : ScalarEquation c.k a b) :
    0<a ∧ ∃u : PeriodicSupportProfile a b c.period,u.k=c.k := by
  have den : a^2+b^2≠0 := by
    intro h
    have aa : a=0 := by nlinarith only [sq_nonneg a,sq_nonneg b,h]
    have bb : b=0 := by nlinarith only [sq_nonneg a,sq_nonneg b,h]
    exact not_zero_scalar_fit c hk nz (by simpa only [aa,bb] using law)
  obtain ⟨u,eqn⟩:=(scalarEquation_iff_exists_periodicSupportProfile hk c.periodic_k nz den).mp law
  exact ⟨u.dilation_pos c.period_pos,u,eqn⟩

#print axioms positive_of_closed_scalar_fit
end ClosedSimilarity.IntrinsicRecognition
