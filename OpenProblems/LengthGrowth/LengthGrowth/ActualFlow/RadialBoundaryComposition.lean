import LengthGrowth.ActualFlow.RadialBoundaryJets

noncomputable section
open Set
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

theorem regularJets.scalar {I:Set ℝ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a:ℝ→ℝ→ℝ} {b:ℝ→ℝ→E} (sa:∀t∈I,ContDiff ℝ ∞ (a t)) (sb:∀t∈I,ContDiff ℝ ∞ (b t))
    (j:ℕ) (ha:regularJets I j a) (hb:regularJets I j b) :
    regularJets I j (fun t u=>a t u • b t u) := by
  let F:=fun (z:ℝ×E)=>z.1 • z.2
  have sF : ContDiff ℝ ∞ F := contDiff_fst.smul contDiff_snd
  exact regularJets.outer isOpen_univ F sF.contDiffOn j (fun t u=>(a t u,b t u))
    (fun t ht=>(sa t ht).prodMk (sb t ht)) (regularJets.pair sa sb j ha hb) (fun _ _ _=>mem_univ _)

theorem regularJets.relabel {I:Set ℝ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f:ℝ→ℝ→E) (g:ℝ→ℝ→ℝ) (sf:∀t∈I,ContDiff ℝ ∞ (f t)) (sg:∀t∈I,ContDiff ℝ ∞ (g t))
    (j:ℕ) (hf:regularJets I j f) (hg:regularJets I j g) :
    regularJets I j (fun t u=>f t (g t u)) := by
  induction j generalizing f g with
  | zero =>
    exact hf.continuous.comp (continuousOn_fst.prodMk hg.continuous) (fun _ hz=>⟨hz.1,mem_univ _⟩)
  | succ j ih =>
    have c : ContinuousOn (Function.uncurry (fun t u=>f t (g t u))) (cylinder I) :=
      hf.continuous.comp (continuousOn_fst.prodMk hg.continuous) (fun _ hz=>⟨hz.1,mem_univ _⟩)
    refine ⟨c,?_⟩
    have df t (ht:t∈I) := (contDiff_infty_iff_deriv.mp (sf t ht)).2
    have dg t (ht:t∈I) := (contDiff_infty_iff_deriv.mp (sg t ht)).2
    have right := ih (spaceD f) g df sg hf.2 hg.lower
    have prod := regularJets.scalar dg (fun t ht=>(df t ht).comp (sg t ht)) j hg.2 right
    apply regularJets.congr _ j prod
    intro t ht
    funext u
    exact (((sf t ht).differentiable (by simp) (g t u)).hasDerivAt.scomp u
      ((sg t ht).differentiable (by simp) u).hasDerivAt).deriv

theorem regularJets.inverse {I:Set ℝ} (θ g:ℝ→ℝ→ℝ)
    (sθ:∀t∈I,ContDiff ℝ ∞ (θ t)) (sg:∀t∈I,ContDiff ℝ ∞ (g t))
    (inc:∀t∈I,∀u,0<deriv (θ t) u) (right:∀t∈I,∀y,θ t (g t y)=y)
    (cg:ContinuousOn (Function.uncurry g) (cylinder I)) (j:ℕ) (hθ:regularJets I j θ) :
    regularJets I j g := by
  induction j with
  | zero=>exact cg
  | succ j ih=>
    refine ⟨cg,?_⟩
    have dt t (ht:t∈I) := (contDiff_infty_iff_deriv.mp (sθ t ht)).2
    let B:=fun t u=>deriv (θ t) (g t u)
    have sb t (ht:t∈I) : ContDiff ℝ ∞ (B t) := (dt t ht).comp (sg t ht)
    have jb := regularJets.relabel (spaceD θ) g dt sg j hθ.2 (ih hθ.lower)
    have inv : regularJets I j (fun t u=>(B t u)⁻¹) := regularJets.outer isOpen_Ioi
      (fun x:ℝ=>x⁻¹) (fun x hx=>(contDiffAt_inv ℝ (show x≠0 from ne_of_gt hx)).contDiffWithinAt) j
      B sb jb (fun t ht u=>inc t ht (g t u))
    apply regularJets.congr _ j inv
    intro t ht
    funext y
    have d:=(((sθ t ht).differentiable (by simp) (g t y)).hasDerivAt.comp y
      ((sg t ht).differentiable (by simp) y).hasDerivAt).deriv
    rw [show θ t ∘ g t=id from funext (right t ht),deriv_id] at d
    change deriv (g t) y=(deriv (θ t) (g t y))⁻¹
    field_simp [(inc t ht (g t y)).ne']
    linarith only [d]

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.regularJets.inverse
