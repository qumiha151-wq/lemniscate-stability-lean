import Migration.Density.Cubic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Migration.Density.Initial

/-! Surjectivity from a trivial boundary kernel. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-- A shooting argument that does not assume uniqueness of the Cauchy
problem. The relation may be multivalued before matching is imposed. -/
theorem shoot {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ (E × E)) (full : ∀ x, ∃ y, (x,y) ∈ S)
    (inject : ∀ x, (x,0) ∈ S → x=0) (t : E) :
    ∃ x, (x,t) ∈ S := by
  let f := (LinearMap.fst ℂ E E).comp S.subtype
  let g := (LinearMap.snd ℂ E E).comp S.subtype
  have u : Function.Surjective f := by
    intro x
    obtain ⟨y,e⟩ := full x
    exact ⟨⟨(x,y),e⟩,rfl⟩
  obtain ⟨j,l⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr u)
  have a (x : E) : (x,g (j x))∈ S := by
    have z := (j x).property
    have e : f (j x)=x := DFunLike.congr_fun l x
    change (f (j x),g (j x))∈S at z
    rwa [e] at z
  have b : Function.Injective (g.comp j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    apply inject
    have h := a x
    change g (j x)=0 at e
    rwa [e] at h
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp b t
  refine ⟨x,?_⟩
  rw [←hx]
  exact a x

end

section

namespace Piece
open Real
variable {w : Chart} {l m : ℂ}

def combine (f : Piece w l) (g : Piece w m) (a b t : ℂ) (h : t=a*l+b*m) :
    Piece w t where
  a := a*f.a+b*g.a
  y := fun x => a*f.y x+b*g.y x
  z := fun x => a*f.z x+b*g.z x
  b := fun x => a*f.b x+b*g.b x
  r := fun x => a*f.r x+b*g.r x
  I := fun x => a*f.I x+b*g.I x
  cy := (continuous_const.mul f.cy).add (continuous_const.mul g.cy)
  cz := (continuous_const.mul f.cz).add (continuous_const.mul g.cz)
  cb := (continuous_const.mul f.cb).add (continuous_const.mul g.cb)
  cr := (continuous_const.mul f.cr).add (continuous_const.mul g.cr)
  ci := (continuous_const.mul f.ci).add (continuous_const.mul g.ci)
  trace := fun x => by rw [f.trace x,g.trace x];ring
  dy := fun x r => ((f.dy x r).const_mul a).add ((g.dy x r).const_mul b)
  dz := fun x r => by
    convert ((f.dz x r).const_mul a).add ((g.dz x r).const_mul b) using 1 <;> try rfl
    rw [h]
    ring
  db := fun x r => by
    convert ((f.db x r).const_mul a).add ((g.db x r).const_mul b) using 1 <;> try rfl
    rw [h]
    ring
  di := fun x r => by
    convert ((f.di x r).const_mul a).add ((g.di x r).const_mul b) using 1 <;> try rfl
    rw [h]
    ring

theorem origin_combine (f : Piece w l) (g : Piece w m) (a b t : ℂ) (h : t=a*l+b*m) :
    (combine f g a b t h).origin=a • f.origin+b • g.origin := rfl

theorem edge_combine (f : Piece w l) (g : Piece w m) (a b t : ℂ) (h : t=a*l+b*m) :
    (combine f g a b t h).edge=a • f.edge+b • g.edge := rfl
end Piece

end

section

namespace Chart
variable (w : Chart)

def relation : Submodule ℂ (Values × Values) where
  carrier := {p | ∃ f : Piece w 0, f.origin=p.1 ∧ f.edge=p.2}
  zero_mem' := by
    obtain ⟨f,_⟩ := w.solve_piece 0 0
    exact ⟨Piece.combine f f 0 0 0 (by ring),by simp [Piece.origin_combine],
      by simp [Piece.edge_combine]⟩
  add_mem' := by
    rintro u v ⟨f,a,b⟩ ⟨g,c,d⟩
    refine ⟨Piece.combine f g 1 1 0 (by ring),?_,?_⟩
    · simp only [Piece.origin_combine,a,c,one_smul,Prod.fst_add]
    · simp only [Piece.edge_combine,b,d,one_smul,Prod.snd_add]
  smul_mem' := by
    rintro k v ⟨f,a,b⟩
    refine ⟨Piece.combine f f k 0 0 (by ring),?_,?_⟩
    · simp [Piece.origin_combine,a]
    · simp [Piece.edge_combine,b]

theorem full (x : Values) : ∃ y : Values, (x,y)∈w.relation := by
  obtain ⟨f,a⟩ := w.solve_piece 0 x
  exact ⟨f.edge,f,a,rfl⟩

theorem match_edges
    (ker : ∀ f : Piece w 0, f.edge=0 → f.origin=0) :
    ∃ f : Piece w 1, f.edge = 0 := by
  have j : ∀ x, (x,0)∈w.relation → x=0 := by
    rintro x ⟨f,a,b⟩
    exact a.symm.trans (ker f b)
  obtain ⟨g,_⟩ := w.solve_piece 1 0
  obtain ⟨_,f,_,c⟩ := shoot w.relation w.full j g.edge
  change f.edge=g.edge at c
  refine ⟨Piece.combine g f 1 (-1) 1 (by ring),?_⟩
  simp [Piece.edge_combine,c]

end Chart

end

end MigrationGeometry.Density
