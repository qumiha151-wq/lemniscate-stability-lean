import SolitonClassification.ArcJoin
import SolitonClassification.ArcGerm

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : B} {x y z : E} {f g : ℝ → E} {s t : ℝ}

theorem Walk.translate (d : Walk b g 0 t) (s : ℝ) :
    Walk b (fun u => g (u-s)) s (s+t) := by
  intro u hu
  have h : u-s∈uIcc 0 t := by
    rw [mem_uIcc] at hu ⊢
    rcases hu with a|a
    · exact Or.inl ⟨by linarith [a.1],by linarith [a.2]⟩
    · exact Or.inr ⟨by linarith [a.1],by linarith [a.2]⟩
  simpa only [one_smul,Function.comp_def] using
    (d (u-s) h).scomp u ((hasDerivAt_id' u).sub_const s)

theorem Reach.trans (h : Reach b x s y) (d : Reach b y t z) :
    Reach b x (s+t) z := by
  obtain ⟨f,a,rfl,l⟩ := h
  obtain ⟨g,c,rfl,r⟩ := d
  obtain ⟨v,p,q,w⟩ := l.join (r.translate s) (by simpa only [sub_self] using c.symm)
  exact ⟨v,p.trans a,by simpa only [add_sub_cancel_left] using q,w⟩

/-- Continue a real analytic germ by freezing the first duration.
The second duration may have either sign. -/
theorem continue_at (h : Good (b,x,s)) (d : Reach b x s y)
    (w : Good (b,y,t-s)) : Good (b,x,t) := by
  obtain ⟨f,a,r⟩ := h
  obtain ⟨g,c,u⟩ := w
  have id := d.unique r.self_of_nhds
  let p : Data := (b,x,t)
  let v := fun q : Data => (q.1,q.2.1,s)
  let k := fun q : Data => (q.1,f (v q),q.2.2-s)
  have eq : k p=(b,y,t-s) := by simp only [k,p,v,id]
  have dv : ContDiffAt ℝ ω v p := by unfold v; fun_prop
  have df : ContDiffAt ℝ ω (fun q => f (v q)) p := a.comp p dv
  have dk : ContDiffAt ℝ ω k p :=
    contDiffAt_fst.prodMk (df.prodMk (contDiffAt_snd.snd.sub contDiffAt_const))
  rw [←eq] at c u
  refine ⟨g ∘ k,c.comp p dk,?_⟩
  filter_upwards [dv.continuousAt.eventually r,dk.continuousAt.eventually u] with q hr hu
  have e := hr.trans hu
  change Reach q.1 q.2.1 (s+(q.2.2-s)) (g (k q)) at e
  rw [add_sub_cancel] at e
  exact e

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Reach.trans
#print axioms ClosedSimilarity.ShapeMoments.Shooting.continue_at
