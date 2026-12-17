import SolitonClassification.Contact.Elimination
import SolitonClassification.Contact.Disconjugacy

/-! Successive Rolle steps and a dimension-independent criterion for disconjugacy. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Chain
open Observation
variable {a b B : ℝ} {n m : ℕ}
variable {F : Field} {X Y Z P : Path}

variable {R : Path}
variable (h : Adapt n a b F m P X) (g : Adapt n a b F m R Z) (d : Law n a b B F)
    (k : B*(b-a)<1) (v : m+1<n) (w : ∀ t∈Icc a b, Z t m≠0)

include h g d k v w

theorem Adapt.critical {t : ℝ} (ht : t∈Ioo a b)
    (e : derivWithin (ratio m X Z) (Icc a b) t=0) :
    cut m X Z t (m+1)=0 := by
  have p := Ioo_subset_Icc_self ht
  have j := Icc_mem_nhds ht.1 ht.2
  have c := h.lower g w
  obtain ⟨E,s,f,r⟩ := h.difference g d (by omega) w p
  have z (i : ℕ) (hi : i<m+1) : F t (cut m X Z t) i+E t i=0 := by
    have q := (r i (by omega)).hasDerivAt j
    rw [e,zero_mul,sub_zero] at q
    apply q.unique
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [j] with t ht using c t ht i hi
  have y (i : ℕ) (hi : i<n) : ∃ x∈Icc a b, E x i=0 := by
    rcases lt_or_ge i m with l|l
    · have u := (d.next t p (cut m X Z t) i (by omega)
        (fun o ho => c t p o (by omega))).mpr (c t p _ (by omega))
      exact ⟨t,p,by linarith only [z i (by omega),u]⟩
    · exact ⟨a,left_mem_Icc.mpr (p.1.trans p.2),f i l hi⟩
  have i := d.mixed k s y t p m (by omega)
  apply (d.next t p _ _ v (fun o ho => c t p o (by omega))).mp
  linarith only [i,z m (by omega)]

theorem Adapt.rolle {r : ℕ} (z : Zeros (fun t => X t m) a b (r+1)) :
    Zeros (fun t => cut m X Z t (m+1)) a b r := by
  obtain ⟨x,j,u⟩ := z
  let f := ratio m X Z
  have q (i : Fin (r+1)) : f (x i)=0 := by simp [f,ratio,(u i).2]
  have r₀ (t : ℝ) (ht : t∈Icc a b) :
      HasDerivWithinAt f (derivWithin f (Icc a b) t) (Icc a b) t :=
    h.ratio_rate g (by omega) ht (w t ht)
  have y (i : Fin r) : ∃ t, x i.castSucc<t ∧ t<x i.succ ∧ t∈Icc a b ∧ cut m X Z t (m+1)=0 := by
    have l := (u i.castSucc).1.1
    have b₀ := (u i.succ).1.2
    have inside : Ioo (x i.castSucc) (x i.succ) ⊆ Ioo a b := Ioo_subset_Ioo l b₀
    obtain ⟨t,p,e⟩ := exists_hasDerivAt_eq_zero (j (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
      ((show ContinuousOn f (Icc a b) from
        fun t ht => (r₀ t ht).continuousWithinAt).mono (Icc_subset_Icc l b₀))
      ((q i.castSucc).trans (q i.succ).symm)
      (fun t ht => (r₀ t (Ioo_subset_Icc_self (inside ht))).hasDerivAt
        (Icc_mem_nhds (inside ht).1 (inside ht).2))
    exact ⟨t,p.1,p.2,Ioo_subset_Icc_self (inside p),h.critical g d k v w (inside p) e⟩
  choose t o p f' a' using y
  refine ⟨t,?_,fun i => ⟨f' i,a' i⟩⟩
  intro i l il
  have u : i.succ ≤ l.castSucc := by change i.val+1 ≤ l.val; exact il
  exact (p i).trans_le ((j.monotone u).trans (o l).le)

end Chain

end

section

namespace Chain
open Observation
variable {a b B : ℝ} {n m : ℕ}
variable {F : Field} {X Y Z P : Path}

theorem Law.layers (d : Law n a b B F) (u : a≤b) (k : B*(b-a)<1) (hm : m<n) :
    ∀ P, Sol n a b F P → ∃ X, Adapt n a b F m P X ∧
      (Zeros (fun t => P t 0) a b n → Zeros (fun t => X t m) a b (n-m)) := by
  induction m with
  | zero => exact fun P h => ⟨P,d.first h,fun z => z⟩
  | succ m ih =>
    have v : m<n := by omega
    obtain ⟨R,p,e⟩ := d.unit u k m
    obtain ⟨Z,g,_⟩ := ih v R p
    have s : Tail n m a R := fun i hi l => (e i l).trans (if_neg (ne_of_gt hi))
    have r : R a m≠0 := by rw [e m v,if_pos rfl];norm_num
    have w := g.pivot d k v s r
    intro P h
    obtain ⟨X,f,y⟩ := ih v P h
    refine ⟨_,f.shift g d v w s,fun z => f.rolle g d k hm w ?_⟩
    rw [show n-(m+1)+1=n-m by omega]
    exact y z

/-- Disconjugacy with no dimension factor. The bound on the sum of
absolute values in each row, times the interval length, must be below
one. Only continuity of the coefficients is used. -/
theorem Law.disconjugate (d : Law n a b B F) (u : a≤b) (k : B*(b-a)<1)
    (h : Sol n a b F P) (z : Zeros (fun t => P t 0) a b n) :
    ∀ t∈Icc a b, ∀ i<n, P t i=0 := by
  classical
  apply d.mixed k h
  intro i hi
  refine ⟨a,left_mem_Icc.mpr u,?_⟩
  by_contra j
  let S := (Finset.range n).filter (fun i => P a i≠0)
  have r : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,j⟩⟩
  let m := S.max' r
  obtain ⟨b₀,c⟩ := Finset.mem_filter.mp (show m∈S from Finset.max'_mem S r)
  have v := Finset.mem_range.mp b₀
  have q : Tail n m a P := by
    intro o ho l
    by_contra e
    exact not_le.mpr ho (Finset.le_max' S o (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,e⟩))
  obtain ⟨X,f,y⟩ := d.layers u k v P h
  obtain ⟨x,_,w⟩ := y z
  let o : Fin (n-m) := ⟨0,by omega⟩
  exact c (f.erase d k v q (w o).1 (w o).2)

end Chain

end

end ClosedSimilarity.ShapeMoments.Contact
