import SolitonClassification.Families.Picture

/-! # Analytic recovery and recurrent images -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
theorem every_input (A : Catalogue 4 base) (r : Directed A) :
    ∃ c : ClosedUnitFrenetCurve, c.period=code A r 0 ∧
      (∀ t, c.x t=route (code A r) t .x ∧ c.y t=route (code A r) t .y ∧
        c.tx t=route (code A r) t .tx ∧ c.ty t=route (code A r) t .ty ∧
        c.k t=route (code A r) t .k ∧ c.v t=route (code A r) t .v) ∧
      Images.SelfSimilar c ∧ Describes (code A r) c :=
  produces (code_valid A r)

theorem image_real {p : Signature} (h : Canonical p) :
    realized (picture (Shooting.cut p)) := by
  obtain ⟨c,_,w,j,_⟩ := produces h
  refine ⟨c,j,congrArg Set.range ?_⟩
  funext s
  unfold Images.pos point
  rw [same_route (cut_attach (Shooting.cut p) 0), (w s).1,(w s).2.1]

theorem every_picture (A : Catalogue 4 portraits) (r : A.Input) :
    realized (picture (imageKey A r)) :=
  image_real (prime_canonical (A.inside r).1)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
theorem recurring (A : Catalogue 4 base) (c : ClosedUnitFrenetCurve) :
    Images.Recurs c ↔ ∃! r : Directed A,Describes (code A r) c :=
  (Images.three_criteria c).1.symm.trans (directed A c)

/-- A fixed number of traversals has an analytic readout. -/
def dividePeriod (n : ℕ) (p : Signature) := resize p (p 0 / (↑n+1))

theorem divide_analytic (n : ℕ) : ContDiff ℝ ω (dividePeriod n) := by
  apply contDiff_pi.mpr
  intro i;fin_cases i <;> simp [dividePeriod,resize,attach,Shooting.cut] <;> fun_prop

theorem undo (p : Signature) (n : ℕ) :
    dividePeriod n (repeatCode p (n+1))=p := by
  have e : (n:ℝ)+1≠0 := by positivity
  unfold dividePeriod repeatCode
  rw [resize_pos, Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ e]
  rw [resize,resize_cut,attach_cut]

theorem analytic_readout (P : Patch 4 Signature) (n : ℕ) :
    ∃ D : Signature → Space P.dim, ContDiff ℝ ω D ∧
      ∀ x∈cube P.dim,D (repeatCode (P.param x) (n+1))=x :=
  ⟨_,P.inverse.comp (divide_analytic n),by
    intro x h;rw [Function.comp_apply,undo,P.recover x h]⟩

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.every_input
#print axioms ClosedSimilarity.Families.image_real
#print axioms ClosedSimilarity.Families.every_picture
#print axioms ClosedSimilarity.Families.recurring
#print axioms ClosedSimilarity.Families.analytic_readout
