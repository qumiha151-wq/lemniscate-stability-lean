import SolitonClassification.Families.Turning

/-! # Analytic paths through distinct images -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
def drawing (p : Signature) := picture (Shooting.cut p)

theorem separate {p q : Signature} (hp : p∈portraits) (hq : q∈portraits) :
    Related (drawing p) (drawing q) ↔ p=q := by
  constructor
  · intro k
    have a := (all_images _).mp (image_real (prime_canonical hq.1))
    have e : Shooting.cut p=Shooting.cut q :=
      a.unique ⟨hp.2,k⟩ ⟨hq.2,Related.refl _⟩
    have d : Primitive (Shooting.cut q) (p 0) := by rw [←e];exact hp.1
    have t : p 0=q 0 := IsLeast.unique d hq.1
    exact (attach_cut p).symm.trans (by rw [e,t,attach_cut])
  · rintro rfl;exact Related.refl _

theorem drawing_onto (S : Set ℂ) :
    realized S ↔ ∃! p,p∈portraits ∧ Related (drawing p) S := by
  obtain ⟨A⟩ := picture_catalogue
  constructor
  · intro r
    obtain ⟨i,v,_⟩ := (pictures A _).mp r
    exact ⟨_,⟨A.inside i,v⟩,fun _ h =>
      (separate h.1 (A.inside i)).mp (h.2.trans v.symm)⟩
  · rintro ⟨p,⟨h,j⟩,_⟩
    exact related_realized (image_real (prime_canonical h.1)) j

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
/-- A regular analytic deformation through genuinely different plane images. -/
def Flexible (p : Signature) :=
  ∃ (g : ℝ → Signature) (m : ℤ), g 0=p ∧ ContDiff ℝ ω g ∧ (∀ t,deriv g t≠0) ∧
    (∀ t,g t∈portraits ∧ realized (drawing (g t)) ∧ total (g t)=m*(2*Real.pi)) ∧
    (∀ s t,Related (drawing (g s)) (drawing (g t)) ↔ s=t) ∧
    ContDiff ℝ ω (fun z : ℝ × ℝ => route (g z.1) z.2)

theorem flexible_of_arc {p : Signature} (h : ArcThrough portraits p) :
    Flexible p := by
  obtain ⟨g,a,j,e,b,w⟩ := regular_arc h
  have q (t : ℝ) := prime_canonical (b t).1
  obtain ⟨m,k,_⟩ := constant_winding isPreconnected_univ univ_nonempty
    a.continuous.continuousOn (fun t _ => q t)
  refine ⟨g,m,e,a,w,fun t => ⟨b t,image_real (q t),k t trivial⟩,?_,?_⟩
  · exact fun s t => (separate (b s) (b t)).trans j.eq_iff
  · exact route_analytic.comp ((a.comp contDiff_fst).prodMk contDiff_snd)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
theorem rigid_countable : {p | p∈portraits ∧ ¬Flexible p}.Countable := by
  apply portraits_tame.exceptional.mono
  rintro p ⟨a,b⟩
  exact ⟨a,mt flexible_of_arc b⟩

/-- Up to similarities, all but countably many images are on analytic
families of pairwise inequivalent images, with constant signed turning. -/
theorem deformation :
    ∃ D : Set (Set ℂ),D.Countable ∧ (∀ S∈D,realized S) ∧
      ∀ S,realized S → (∀ B∈D,¬Related B S) →
        ∃ p,Flexible p ∧ Related (drawing p) S := by
  refine ⟨_,rigid_countable.image drawing,?_,?_⟩
  · rintro _ ⟨p,h,rfl⟩;exact image_real (prime_canonical h.1.1)
  · intro S h a
    obtain ⟨p,⟨hp,e⟩,_⟩ := (drawing_onto S).mp h
    exact ⟨p,by_contra fun z => a _ ⟨p,⟨hp,z⟩,rfl⟩ e,e⟩

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.separate
#print axioms ClosedSimilarity.Families.drawing_onto
#print axioms ClosedSimilarity.Families.flexible_of_arc
#print axioms ClosedSimilarity.Families.rigid_countable
#print axioms ClosedSimilarity.Families.deformation
