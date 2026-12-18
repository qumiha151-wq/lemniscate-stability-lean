import SolitonClassification.Families.Arcs

/-! # Constant signed turning on each chart -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

theorem connected_cube (d : ℕ) : IsPreconnected (cube d) := by
  have e : cube d=univ.pi (fun _ : Fin d => Ioo (0:ℝ) 1) := by
    ext x;simp [cube,Set.mem_pi]
  rw [e]
  exact (convex_pi (𝕜:=ℝ) fun _ _ => convex_Ioo _ _).isPreconnected

theorem countable_singleton {s : Set ℝ} (h : s.Countable) (k : IsPreconnected s) :
    s.Subsingleton := by
  have small {x y : ℝ} (a : x∈s) (b : y∈s) : y≤x := by
    by_contra! w
    have i := k.Icc_subset a b
    have t : (1/2:ℝ)∈Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have e (r : ℝ) : x+(y-x)*glide (1/2) r∈s := by
      obtain ⟨l,u⟩ := glide_mem t r
      apply i;constructor <;> nlinarith only [l,u,w]
    have := h.to_subtype
    have j : Function.Injective (fun r => (⟨_,e r⟩ : s)) := by
      intro r u q
      exact glide_injective t (mul_left_cancel₀ (sub_pos.mpr w).ne'
        (add_left_cancel (congrArg Subtype.val q)))
    exact not_countable j.countable
  exact fun _ a _ b => le_antisymm (small b a) (small a b)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
def total (p : Signature) := ∫ s in (0:ℝ)..p 0,route p s .k

theorem total_continuous : Continuous total := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun p s => route p s .k) ?_ (continuous_apply 0)
  exact (contDiff_pi.mp route_analytic Slot.k).continuous

theorem total_integer {p : Signature} (h : Canonical p) :
    ∃ m : ℤ,total p=m*(2*Real.pi) := by
  obtain ⟨c,e,g,_⟩ := produces h
  obtain ⟨m,v⟩ := c.lowBendingCurve.curvature_turns_integer
  refine ⟨m,?_⟩
  change (∫ s in (0:ℝ)..c.period,c.k s)=_ at v
  have z : c.k=fun t => route p t .k := funext fun t => (g t).2.2.2.2.1
  rw [e,z] at v
  exact v

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
theorem constant_winding {X : Type} [TopologicalSpace X] {V : Set X}
    (o : IsPreconnected V) (v : V.Nonempty) {f : X → Signature}
    (a : ContinuousOn f V) (h : ∀ x∈V,Canonical (f x)) :
    ∃! m : ℤ,∀ x∈V,total (f x)=m*(2*Real.pi) := by
  obtain ⟨x,hx⟩ := v
  obtain ⟨m,l⟩ := total_integer (h x hx)
  have b : ((total ∘ f) '' V).Countable := by
    apply (countable_range (fun n : ℤ => n*(2*Real.pi))).mono
    rintro _ ⟨y,w,rfl⟩
    obtain ⟨n,t⟩ := total_integer (h y w)
    exact ⟨n,t.symm⟩
  have d := countable_singleton b (o.image (total ∘ f) (total_continuous.comp_continuousOn a))
  refine ⟨m,fun y j => (d ⟨y,j,rfl⟩ ⟨x,hx,rfl⟩).trans l,?_⟩
  intro n e
  exact Int.cast_injective (mul_right_cancel₀ (by positivity : (2:ℝ)*Real.pi≠0)
    ((e x hx).symm.trans l))

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
theorem winding_label (P : Patch 4 Signature)
    (h : ∀ x∈cube P.dim,prime (P.param x)) (n : ℕ) :
    ∃! m : ℤ,∀ x∈cube P.dim,total (repeatCode (P.param x) (n+1))=m*(2*Real.pi) :=
  constant_winding (connected_cube P.dim)
    ⟨fun _ => 1/2,fun _ => ⟨by norm_num,by norm_num⟩⟩
    ((repeat_analytic (n+1)).continuous.comp_continuousOn P.analytic.continuousOn)
    (fun x hx => repeat_canonical (h x hx) _ (Nat.succ_pos _))

theorem prime_winding {s : Set Signature} (A : Catalogue 4 s)
    (h : ∀ p∈s,prime p) (i : A.Index) :
    ∃! m : ℤ,∀ x∈cube (A.chart i).dim,total ((A.chart i).param x)=m*(2*Real.pi) :=
  constant_winding (connected_cube (A.chart i).dim)
    ⟨fun _ => 1/2,fun _ => ⟨by norm_num,by norm_num⟩⟩
    (A.chart i).analytic.continuousOn (fun x hx =>
      prime_canonical (h _ (A.inside ⟨i,x,hx⟩)))

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.connected_cube
#print axioms ClosedSimilarity.Families.countable_singleton
#print axioms ClosedSimilarity.Families.total_continuous
#print axioms ClosedSimilarity.Families.total_integer
#print axioms ClosedSimilarity.Families.constant_winding
#print axioms ClosedSimilarity.Families.winding_label
#print axioms ClosedSimilarity.Families.prime_winding
