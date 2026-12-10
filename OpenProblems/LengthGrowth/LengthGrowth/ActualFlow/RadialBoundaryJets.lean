import LengthGrowth.ActualFlow.RadialBoundaryInverse
import LengthGrowth.ActualFlow.FamilyRegularity

noncomputable section
open Set
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

abbrev cylinder (I:Set ℝ) := I ×ˢ (univ:Set ℝ)
abbrev spaceD {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:ℝ→ℝ→E) := fun t=>deriv (f t)
def regularJets {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (I:Set ℝ) :
    ℕ → (ℝ→ℝ→E) → Prop
  | 0,f => ContinuousOn (Function.uncurry f) (cylinder I)
  | j+1,f => ContinuousOn (Function.uncurry f) (cylinder I) ∧ regularJets I j (spaceD f)

section
variable {I:Set ℝ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g:ℝ→ℝ→E}

theorem regularJets.continuous {j:ℕ} (h:regularJets I j f) :
    ContinuousOn (Function.uncurry f) (cylinder I) := by cases j with
    | zero => exact h
    | succ j => exact h.1

theorem regularJets.congr (eqn:∀t∈I,g t=f t) (j:ℕ) (h:regularJets I j f) : regularJets I j g := by
  induction j generalizing f g with
  | zero => exact h.continuous.congr (fun z hz=>congrFun (eqn _ hz.1) z.2)
  | succ j ih => exact ⟨h.continuous.congr (fun z hz=>congrFun (eqn _ hz.1) z.2),
      ih (fun t ht=>congrArg deriv (eqn t ht)) h.2⟩

theorem regularJets.lower {j:ℕ} (h:regularJets I (j+1) f) : regularJets I j f := by
  induction j generalizing f with
  | zero => exact h.1
  | succ j ih => exact ⟨h.1,ih h.2⟩

theorem regularJets.pair {g:ℝ→ℝ→F} (sf:∀t∈I,ContDiff ℝ ∞ (f t))
    (sg:∀t∈I,ContDiff ℝ ∞ (g t)) (j:ℕ) (hf:regularJets I j f) (hg:regularJets I j g) :
    regularJets I j (fun t u=>(f t u,g t u)) := by
  induction j generalizing f g with
  | zero=>exact hf.continuous.prodMk hg.continuous
  | succ j ih=>
    refine ⟨hf.continuous.prodMk hg.continuous,?_⟩
    have df t (ht:t∈I) := (contDiff_infty_iff_deriv.mp (sf t ht)).2
    have dg t (ht:t∈I) := (contDiff_infty_iff_deriv.mp (sg t ht)).2
    have pair:=ih (f:=spaceD f) (g:=spaceD g) df dg hf.2 hg.2
    apply regularJets.congr _ j pair
    intro t ht
    funext u
    exact (((sf t ht).differentiable (by simp) u).hasDerivAt.prodMk
      ((sg t ht).differentiable (by simp) u).hasDerivAt).deriv

theorem regularJets.outer {U:Set E} (uopen:IsOpen U) (G:E→F) (sG:ContDiffOn ℝ ∞ G U)
    (j:ℕ) (f:ℝ→ℝ→E) (sf:∀t∈I,ContDiff ℝ ∞ (f t)) (hf:regularJets I j f)
    (maps:∀t∈I,∀u,f t u∈U) : regularJets I j (fun t u=>G (f t u)) := by
  induction j generalizing E F with
  | zero=> exact sG.continuousOn.comp hf (fun z hz=>maps _ hz.1 z.2)
  | succ j ih=>
    refine ⟨sG.continuousOn.comp hf.1 (fun z hz=>maps _ hz.1 z.2),?_⟩
    let V := U ×ˢ (univ:Set E)
    let H := fun p:E×E=>fderiv ℝ G p.1 p.2
    have sH : ContDiffOn ℝ ∞ H V :=
      ((sG.fderiv_of_isOpen uopen (by simp)).comp contDiffOn_fst (fun _ h=>h.1)).clm_apply contDiffOn_snd
    let B:=fun t u=>(f t u,spaceD f t u)
    have df t (ht:t∈I) := (contDiff_infty_iff_deriv.mp (sf t ht)).2
    have sb t (ht:t∈I) : ContDiff ℝ ∞ (B t) := (sf t ht).prodMk (df t ht)
    have regularB:=regularJets.pair sf df j hf.lower hf.2
    have h:=ih (uopen.prod isOpen_univ) H sH B sb regularB (fun t ht u=>⟨maps t ht u,mem_univ _⟩)
    apply regularJets.congr _ j h
    intro t ht
    funext u
    have dG:=((sG.contDiffAt (uopen.mem_nhds (maps t ht u))).differentiableAt (by simp)).hasFDerivAt
    exact (dG.comp_hasDerivAt u ((sf t ht).differentiable (by simp) u).hasDerivAt).deriv

end
end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.regularJets.outer
