import SolitonClassification.MomentAtlas

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : Label → ℝ} {z w : ℝ → Slot → ℝ}

theorem Loop.derivative (d : Loop b z) (s : ℝ) :
    HasDerivAt z (rhs b (z s)) s :=
  hasDerivAt_pi.mpr fun i => d.law i s

theorem Loop.unique {f g : ℝ → Slot → ℝ} (l : Loop b f) (r : Loop b g)
    {t : ℝ} (same : f t=g t) : f=g := by
  have smooth : ContDiff ℝ 1 (rhs b) := by
    apply contDiff_pi.mpr
    intro i
    cases i <;> simp only [rhs,field,last] <;> fun_prop
  have df := l.derivative
  have dg := r.derivative
  have cf:=continuous_iff_continuousAt.mpr fun s=>(df s).continuousAt
  have cg:=continuous_iff_continuousAt.mpr fun s=>(dg s).continuousAt
  let E:={s|f s=g s}
  have closed : IsClosed E := isClosed_eq cf cg
  have op : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : f x=g x := hx
    obtain ⟨K,V,hV,hK⟩ := (smooth.contDiffAt (x:=f x)).exists_lipschitzOnWith
    have fv : ∀ᶠ s in 𝓝 x,f s∈V := cf.continuousAt hV
    have gv : ∀ᶠ s in 𝓝 x,g s∈V := cg.continuousAt (h ▸ hV)
    exact ODE_solution_unique_of_eventually (v:=fun _=>rhs b) (s:=fun _=>V)
      (Eventually.of_forall fun _=>hK) (fv.mono fun s hs=>⟨df s,hs⟩)
      (gv.mono fun s hs=>⟨dg s,hs⟩) h
  have allE:=(show IsClopen E from ⟨closed,op⟩).eq_univ ⟨t,same⟩
  exact funext fun x=>(show x∈E from allE.symm ▸ mem_univ x)


theorem Marked.same_start {m n : Marked} (d : m.data=n.data)
    (e : m.travel 0=n.travel 0) : m=n := by
  have h : Loop m.data n.travel := d.symm ▸ n.loop
  exact physical_unique d (m.loop.unique h e)

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Loop.unique
#print axioms ClosedSimilarity.ShapeMoments.Marked.same_start
