import SolitonClassification.ArcJets
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Jet

variable {A a b : ℝ} (z : Jet A)

theorem all_zero {u : ℝ} (e : z.vanish u) : ∀ v, z.f v=0 := by
  have c {f g : ℝ → ℝ} (d : ∀ r, HasDerivAt f (g r) r) :
      IsClosed {x | f x=0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun r => (d r).continuousAt) continuous_const
  have cl : IsClosed {x | z.vanish x} :=
    (c z.df).inter ((c z.dg).inter ((c z.dh).inter (c z.dk)))
  have op : IsOpen {x | z.vanish x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have r := step_pos z.pos
    let l := x-step A/2
    let w := x+step A/2
    have p : l<x := by unfold l;linarith
    have q : x<w := by unfold w;linarith
    have v : x∈Icc l w := ⟨p.le,q.le⟩
    have d := z.local_zero (a:=l) (b:=w) (by unfold l w;linarith)
      ⟨x,v,hx.1⟩ ⟨x,v,hx.2.1⟩ ⟨x,v,hx.2.2.1⟩ ⟨x,v,hx.2.2.2⟩
    exact mem_of_superset (Icc_mem_nhds p q) fun _ h => d _ h
  have m := (show IsClopen {x | z.vanish x} from ⟨cl,op⟩).eq_univ ⟨u,e⟩
  intro v
  have a : v∈{x | z.vanish x} := by rw [m];trivial
  exact a.1

theorem between {f g : ℝ → ℝ} (d : ∀ r, HasDerivAt f (g r) r)
    {x y : ℝ} (p : x<y) (a : f x=0) (b : f y=0) :
    ∃ r, x<r ∧ r<y ∧ g r=0 := by
  obtain ⟨r,h,q⟩ := exists_hasDerivAt_eq_zero p
    (show ContinuousOn f (Icc x y) from fun x _ => (d x).continuousAt.continuousWithinAt)
      (a.trans b.symm) (fun r _ => d r)
  exact ⟨r,h.1,h.2,q⟩

theorem four_roots {p q r s : ℝ}
    (sep : s-p≤step A) (u : p<q) (v : q<r) (w : r<s)
    (p₀ : z.f p=0) (q₀ : z.f q=0) (r₀ : z.f r=0) (s₀ : z.f s=0) :
    ∀ x, z.f x=0 := by
  obtain ⟨i,d₁,d₂,d⟩ := between z.df u p₀ q₀
  obtain ⟨j,e₁,e₂,e⟩ := between z.df v q₀ r₀
  obtain ⟨k,f₁,f₂,f⟩ := between z.df w r₀ s₀
  obtain ⟨l,g₁,g₂,g⟩ := between z.dg (d₂.trans e₁) d e
  obtain ⟨m,h₁,h₂,h⟩ := between z.dg (e₂.trans f₁) e f
  obtain ⟨t,t₁,t₂,a⟩ := between z.dh (g₂.trans h₁) g h
  have hp : p∈Icc p s := left_mem_Icc.mpr (by linarith)
  exact z.all_zero (z.local_zero sep ⟨p,hp,p₀⟩
    ⟨i,⟨by linarith, by linarith⟩,d⟩ ⟨l,⟨by linarith,by linarith⟩,g⟩
    ⟨t,⟨by linarith,by linarith⟩,a⟩ p hp)

end Jet

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Jet.all_zero
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Jet.four_roots
