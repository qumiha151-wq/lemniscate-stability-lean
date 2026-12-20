import SolitonClassification.Ray.StoppingSets

/-! # A simultaneous shooting theorem with one first-contact coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Window
open Cube

theorem regular_cut {X : Type} [TopologicalSpace X] {u : X → ℝ → ℝ} {a B q : ℝ}
    {R : X → ℝ} {K : Set X} (h : Regular u a B R K) (b : |q|<B) {x : X}
    (k : x∈side u a B R K (Iic q) ∩ side u a B R K (Ici q)) : x∈target u a B R K q := by
  obtain ⟨⟨v,t,p,l⟩,_,s,d,r⟩ := k
  have i := (h.exit x v).unique p d
  subst s
  have f : u x t=q := le_antisymm l r
  have z := p.2.2.resolve_right (by rw [f];exact b.ne)
  subst t
  exact ⟨v,p.1.1,p.2.1,f⟩

theorem shooting {ι : Type} [Fintype ι] {l r : Space ι} (w : l≤r) (key : ι)
    {u : Space ι → ℝ → ℝ} {a B q : ℝ} {R : Space ι → ℝ}
    (h : Regular u a B R (Icc l r)) (b : |q|<B)
    (left : ∀ x∈Icc l r, x key=l key → ∀ t, Hit u a B R x t → u x t≤q)
    (right : ∀ x∈Icc l r, x key=r key → ∀ t, Hit u a B R x t → q≤u x t)
    (F : Space ι → Space ι)
    (c : ∀ i, i≠key → ContinuousOn (fun x => F x i) (target u a B R (Icc l r) q))
    (lower : ∀ x∈target u a B R (Icc l r) q, ∀ i, i≠key → x i=l i → F x i≤0)
    (upper : ∀ x∈target u a B R (Icc l r) q, ∀ i, i≠key → x i=r i → 0≤F x i) :
    ∃ x∈target u a B R (Icc l r) q, ∀ i, i≠key → F x i=0 := by
  have first (x) (p : x∈Icc l r) :
      x∈side u a B R (Icc l r) (Iic q) ∪ side u a B R (Icc l r) (Ici q) ∧
      (x key=l key → x∈side u a B R (Icc l r) (Iic q)) ∧
      (x key=r key → x∈side u a B R (Icc l r) (Ici q)) := by
    have j : Continuous (u x) := h.field.comp (continuous_const.prodMk continuous_id)
    obtain ⟨t,d⟩ := hit_exists j (h.order x p) (h.start x p)
    exact ⟨(le_total (u x t) q).imp (fun e => ⟨p,t,d,e⟩) (fun e => ⟨p,t,d,e⟩),
      fun v => ⟨p,t,d,left x p v t d⟩,fun v => ⟨p,t,d,right x p v t d⟩⟩
  obtain ⟨x,_,v⟩ := slice_miranda w key (h.side_closed isClosed_Iic) (h.side_closed isClosed_Ici)
    (h.target_closed q) first (fun _ _ => regular_cut h b) F c lower upper
  exact ⟨x,v⟩

end Window

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Window.shooting
