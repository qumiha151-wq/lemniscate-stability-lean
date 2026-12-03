import SolitonClassification.GlobalRowsFit
import SolitonClassification.CurvatureRowRank
import SolitonClassification.ScalarReconstructionEquivalence

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

def firstColumn (k : ℝ→ℝ) := fun x=>k x^2

def passes (k : ℝ→ℝ) : Prop :=
  (∀s,wronskian (firstColumn k) (deriv k) (curvatureLoad k) s=0) ∧
  (∀s,∃i≤6,∃j≤6,rowMinor (firstColumn k) (deriv k) i j s≠0) ∧
  (∃s,minor (firstColumn k) (deriv k) s≠0 ∧ 0<fitA (firstColumn k) (deriv k) (curvatureLoad k) s)

private theorem fit_at {f g h : ℝ→ℝ} {A B s : ℝ} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (law : h=ᶠ[𝓝 s] fun x=>A*f x+B*g x) :
    wronskian f g h s=0 ∧ (minor f g s≠0→fitA f g h s=A) := by
  have h₀:=law.self_of_nhds
  have h₁:=linear_derivatives df dg law 1
  simp only [iteratedDeriv_one] at h₁
  have h₂:=linear_derivatives df dg law 2
  simp only [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] at h₂
  constructor
  · unfold wronskian minor
    rw [h₀,h₁,h₂]
    ring
  · intro nz
    unfold fitA
    apply (div_eq_iff nz).mpr
    unfold minor
    rw [h₀,h₁]
    ring

private theorem original_minor {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) (s : ℝ) :
    minor (firstColumn k) (deriv k) s=rateDet k s := by
  have sq : deriv (firstColumn k) s=(2:ℝ)*k s^(2-1)*deriv k s :=
    ((hk.differentiable (by simp) s).hasDerivAt.pow 2).deriv
  unfold minor rateDet
  rw [sq]
  unfold firstColumn
  ring

/-- Parameter-free finite-derivative recognition for a given smooth periodic
curvature. Spatial closure also requires the usual integral turning condition. -/
theorem recognize_periodic_support {k : ℝ→ℝ} {L : ℝ}
    (hk : ContDiff ℝ ∞ k) (period : Function.Periodic k L) (non : ∃s t,k s≠k t) :
    passes k ↔ ∃a>0,∃b : ℝ,∃u : PeriodicSupportProfile a b L,u.k=k := by
  have df : ContDiff ℝ ∞ (firstColumn k) := hk.pow 2
  have dg := (contDiff_infty_iff_deriv.mp hk).2
  constructor
  · rintro ⟨W,rank,⟨s,ds,pos⟩⟩
    have hF:=force_smooth hk
    have hF' := (contDiff_infty_iff_deriv.mp hF).2
    have hF'' := (contDiff_infty_iff_deriv.mp hF').2
    have dh : ContDiff ℝ ∞ (curvatureLoad k) :=
      ((hk.mul hF'').sub (dg.mul hF')).add ((hk.pow 3).mul hF)
    obtain ⟨a,b,law⟩:=global_coefficients df dg dh W (fun t=>by
      obtain ⟨i,_,j,_,nz⟩:=rank t
      exact ⟨i,j,nz⟩)
    have same:=(fit_at df dg (Filter.Eventually.of_forall law) (s:=s)).2 ds
    rw [same] at pos
    have scalar : ScalarEquation k a b := by
      intro t
      have e:=law t
      dsimp only [curvatureLoad,firstColumn] at e
      unfold numerator supportDerivative
      linear_combination e
    have any : ∃t,k t≠0 := by
      by_contra! all
      obtain ⟨t,v,nz⟩:=non
      exact nz ((all t).trans (all v).symm)
    have den : a^2+b^2≠0 := by positivity
    exact ⟨a,pos,b,(scalarEquation_iff_exists_periodicSupportProfile hk period any den).mp scalar⟩
  · rintro ⟨a,ap,b,u,rfl⟩
    have law (x : ℝ) := load_eq (k:=u.k) (s:=x) (a:=a) (b:=b) (scalarEquation_of_periodicSupportProfile u x)
    have eqn (s : ℝ) : curvatureLoad u.k=ᶠ[𝓝 s] fun x=>a*(firstColumn u.k) x+b*deriv u.k x :=
      Filter.Eventually.of_forall law
    refine ⟨fun s=>(fit_at df dg (eqn s)).1,physical_row_rank u hk ap non,?_⟩
    obtain ⟨s,_,nz⟩:=physical_regular_point_in_every_interval u ap non (show (0:ℝ)<1 by norm_num)
    have dm : minor (firstColumn u.k) (deriv u.k) s≠0 := (original_minor hk s).symm ▸ nz
    exact ⟨s,dm,by rw [(fit_at df dg (eqn s)).2 dm]; exact ap⟩

#print axioms recognize_periodic_support
end ClosedSimilarity.IntrinsicRecognition
