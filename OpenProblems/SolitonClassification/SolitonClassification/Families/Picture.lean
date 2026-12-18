import SolitonClassification.Families.Comparison

/-! # Parametrization of images and joint analyticity -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
def imageKey (A : Catalogue 4 portraits) (r : A.Input) := Shooting.cut (A.value r)

theorem image_key_valid (A : Catalogue 4 portraits) (r : A.Input) :
    ImageDomain (imageKey A r) := (A.inside r).2

theorem image_key_injective (A : Catalogue 4 portraits) : Function.Injective (imageKey A) :=
  unique_basic (S:=portraits) (fun _ a => a.1) A

theorem picture_onto (A : Catalogue 4 portraits) {q : Quad} (h : ImageDomain q) :
    ∃ r,imageKey A r=q := by
  obtain ⟨L,d,_⟩ := shortest h.1.1
  have p : attach q L∈portraits := by
    rw [portraits,mem_ofPred_eq,prime,cut_attach];exact ⟨d,h⟩
  obtain ⟨j,e⟩ := A.onto _ p
  exact ⟨j,by rw [imageKey,e,cut_attach]⟩

theorem reduce_picture (A : Catalogue 4 portraits) (P : Quad → Prop) :
    (∃! q,ImageDomain q ∧ P q) ↔ ∃! r,P (imageKey A r) := by
  constructor
  · rintro ⟨q,⟨h,j⟩,u⟩
    obtain ⟨r,rfl⟩ := picture_onto A h
    exact ⟨r,j,fun s k => image_key_injective A (u _ ⟨image_key_valid A s,k⟩)⟩
  · rintro ⟨r,h,u⟩
    refine ⟨_,⟨image_key_valid A r,h⟩,?_⟩
    rintro q ⟨j,l⟩
    obtain ⟨s,rfl⟩ := picture_onto A j
    exact congrArg _ (u s l)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
/-- Equality of images up to arbitrary plane similarities. -/
theorem pictures (A : Catalogue 4 portraits) (S : Set ℂ) :
    realized S ↔ ∃! r,Related (picture (imageKey A r)) S :=
  (all_images S).trans (reduce_picture A (fun q => Related (picture q) S))

theorem intrinsic (A : Catalogue 4 portraits) (c : ClosedUnitFrenetCurve) :
    Images.SelfSimilar c ↔ ∃! r,LiesIn c (imageKey A r) :=
  (from_image_alone c).trans (reduce_picture A (LiesIn c))

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
theorem repeat_analytic (n : ℕ) : ContDiff ℝ ω (fun p => repeatCode p n) := by
  apply contDiff_pi.mpr
  intro i;fin_cases i <;> simp [repeatCode,resize,attach,Shooting.cut] <;> fun_prop

variable {d : ℕ} {f : Space d → Signature}

/-- Analytic dependence includes arclength and all six entries at once. -/
theorem trajectory (h : AnalyticOnNhd ℝ f (cube d)) :
    AnalyticOnNhd ℝ (fun z : Space d × ℝ => route (f z.1) z.2)
      (cube d ×ˢ univ) := by
  intro z hz
  have l : AnalyticAt ℝ (f ∘ Prod.fst) z :=
    (h z.1 hz.1).comp contDiff_fst.contDiffAt.analyticAt
  exact route_analytic.contDiffAt.analyticAt.comp
    (l.prod contDiff_snd.contDiffAt.analyticAt)

theorem joint (P : Patch 4 Signature) (n : ℕ) :
    AnalyticOnNhd ℝ (fun z : Space P.dim × ℝ => route (repeatCode (P.param z.1) n) z.2)
      (cube P.dim ×ˢ univ) := by
  refine trajectory (f:=fun x => repeatCode (P.param x) n) ?_
  intro x hx
  exact (repeat_analytic n).contDiffAt.analyticAt.comp (P.analytic x hx)

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.picture_onto
#print axioms ClosedSimilarity.Families.reduce_picture
#print axioms ClosedSimilarity.Families.pictures
#print axioms ClosedSimilarity.Families.intrinsic
#print axioms ClosedSimilarity.Families.repeat_analytic
#print axioms ClosedSimilarity.Families.trajectory
#print axioms ClosedSimilarity.Families.joint
