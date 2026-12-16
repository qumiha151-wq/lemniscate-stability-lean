import SolitonClassification.ArcFirst

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- The four-dimensional domain ignores the number of traversals. -/
def Effective (q : Quad) := ∃ L, Canonical (attach q L)
def Primitive (q : Quad) (r : ℝ) :=
  IsLeast {L | Canonical (attach q L)} r

variable {q : Quad} {r : ℝ}

theorem domain_iff (d : Canonical (attach q r)) (t : ℝ) :
    Canonical (attach q t) ↔ t∈durations (attach q r) :=
  repeat_iff ((cut_attach q r).trans (cut_attach q t).symm) d

theorem primitive_iff (d : Canonical (attach q r)) (s : ℝ) :
    Primitive q s ↔ IsLeast (durations (attach q r)) s := by
  have e : {L | Canonical (attach q L)}=durations (attach q r) :=
    Set.ext (fun t => domain_iff d t)
  rw [Primitive,e]

theorem shortest (h : Effective q) : ∃! r, Primitive q r := by
  obtain ⟨r,d⟩ := h
  obtain ⟨s,w⟩ := least d
  exact ⟨s,(primitive_iff d _).mpr w,fun t e => ((primitive_iff d _).mp e).unique w⟩

theorem all_covers (h : Primitive q r) (t : ℝ) :
    Canonical (attach q t) ↔ ∃ n : ℕ, 0<n ∧ t=n*r :=
  (domain_iff h.1 _).trans (multiples ((primitive_iff h.1 r).mp h) t)

theorem unique_cover (h : Primitive q r) (t : ℝ) :
    Canonical (attach q t) ↔ ∃! n : ℕ, 0<n ∧ t=n*r := by
  rw [all_covers h]
  refine ⟨?_,fun w => w.exists⟩
  rintro ⟨n,g,k⟩
  have d : 0<r := (show Canonical (attach q r) from h.1).1
  refine ⟨n,⟨g,k⟩,fun j w => ?_⟩
  exact_mod_cast (mul_right_cancel₀ d.ne' (w.2.symm.trans k) : (j:ℝ)=n)

theorem primitive_no_earlier (h : Primitive q r) {t : ℝ} (d : t∈Ioo 0 r) :
    route (attach q r) t≠initial (attach q r) := by
  intro w
  have j := (domain_iff h.1 t).mpr ⟨d.1,(hit _ _).mpr w⟩
  exact d.2.not_ge (h.2 j)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.shortest
#print axioms ClosedSimilarity.ShapeMoments.Shooting.all_covers
#print axioms ClosedSimilarity.ShapeMoments.Shooting.unique_cover
#print axioms ClosedSimilarity.ShapeMoments.Shooting.primitive_no_earlier
