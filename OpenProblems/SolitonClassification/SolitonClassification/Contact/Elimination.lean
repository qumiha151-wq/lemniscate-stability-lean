import SolitonClassification.Contact.Disconjugacy

/-! Leading components and pointwise elimination by nonvanishing solutions. -/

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

/-- Eliminate m leading slots. At each time the value is lifted to
a genuine solution with the original initial tail. The derivative error
also lifts to a solution, with zero initial tail. -/
structure Adapt (n : ℕ) (a b : ℝ) (F : Field) (m : ℕ) (P X : Path) : Prop where
  vanish : ∀ t∈Icc a b, ∀ i<m, X t i=0
  live : ∀ t∈Icc a b, ∃ Q, Sol n a b F Q ∧ (∀ i, m ≤ i → i<n → Q a i=P a i) ∧ Q t=X t
  error : ∀ t∈Icc a b, ∃ E, Sol n a b F E ∧ (∀ i, m ≤ i → i<n → E a i=0) ∧
    ∀ i<n, HasDerivWithinAt (fun s => X s i) (F t (X t) i+E t i) (Icc a b) t

def Tail (n m : ℕ) (a : ℝ) (P : Path) := ∀ i, m < i → i<n → P a i=0

theorem Law.first (d : Law n a b B F) (h : Sol n a b F P) : Adapt n a b F 0 P P := by
  refine ⟨fun _ _ _ i => (Nat.not_lt_zero _ i).elim,fun t _ => ⟨P,h,fun _ _ _ => rfl,rfl⟩,?_⟩
  intro t ht
  refine ⟨_,d.null,fun _ _ _ => rfl,?_⟩
  intro i hi
  simpa only [add_zero] using h t ht i hi

theorem Adapt.erase (h : Adapt n a b F m P X) (d : Law n a b B F) (k : B*(b-a)<1)
    (v : m<n) (w : Tail n m a P) {t : ℝ} (ht : t∈Icc a b) (e : X t m=0) : P a m=0 := by
  obtain ⟨Q,f,r,j⟩ := h.live t ht
  have l : a∈Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have z (i : ℕ) (hi : i<n) : ∃ t∈Icc a b, Q t i=0 := by
    rcases lt_trichotomy i m with u|rfl|u
    · exact ⟨t,ht,by rw [j,h.vanish t ht _ u]⟩
    · exact ⟨t,ht,by rw [j,e]⟩
    · exact ⟨a,l,(r i u.le hi).trans (w i u hi)⟩
  exact (r m le_rfl v).symm.trans (d.mixed k f z a l m v)

theorem Adapt.pivot (h : Adapt n a b F m P X) (d : Law n a b B F) (k : B*(b-a)<1)
    (v : m<n) (w : Tail n m a P) (c : P a m≠0) :
    ∀ t∈Icc a b, X t m≠0 := fun _ ht e => c (h.erase d k v w ht e)

def ratio (m : ℕ) (X Z : Path) (t : ℝ) := X t m / Z t m

def cut (m : ℕ) (X Z : Path) : Path := fun t => mix (X t) (Z t) (ratio m X Z t)

variable {R : Path}

theorem Adapt.ratio_rate (h : Adapt n a b F m P X) (g : Adapt n a b F m R Z)
    (v : m<n) {t : ℝ} (ht : t∈Icc a b) (w : Z t m≠0) :
    HasDerivWithinAt (ratio m X Z) (derivWithin (ratio m X Z) (Icc a b) t) (Icc a b) t := by
  obtain ⟨_,_,_,r⟩ := h.error t ht
  obtain ⟨_,_,_,q⟩ := g.error t ht
  exact ((r m v).fun_div (q m v) w).differentiableWithinAt.hasDerivWithinAt

theorem Adapt.lower (h : Adapt n a b F m P X) (g : Adapt n a b F m R Z)
    (w : ∀ t∈Icc a b, Z t m≠0) : ∀ t∈Icc a b, ∀ i<m+1, cut m X Z t i=0 := by
  intro t ht i hi
  unfold cut mix ratio
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|r
  · rw [div_mul_cancel₀ _ (w t ht),sub_self]
  · rw [h.vanish t ht i r,g.vanish t ht i r,mul_zero,sub_zero]

end Chain

end

section

namespace Chain
open Observation
variable {a b B : ℝ} {n m : ℕ}
variable {F : Field} {X Y Z P : Path}

variable {R : Path}
variable (h : Adapt n a b F m P X) (g : Adapt n a b F m R Z) (d : Law n a b B F)
    (v : m<n) (w : ∀ t∈Icc a b, Z t m≠0)

include h g d v w

theorem Adapt.difference {t : ℝ} (ht : t∈Icc a b) :
    ∃ E, Sol n a b F E ∧ (∀ i, m ≤ i → i<n → E a i=0) ∧
    ∀ i<n, HasDerivWithinAt (fun s => cut m X Z s i)
      (F t (cut m X Z t) i + (E t i-derivWithin (ratio m X Z) (Icc a b) t*Z t i))
      (Icc a b) t := by
  obtain ⟨A,s,u,j⟩ := h.error t ht
  obtain ⟨C,r,f,l⟩ := g.error t ht
  refine ⟨_,s.combine d r (ratio m X Z t),?_,?_⟩
  · intro i hi q
    rw [comb,mix,u i hi q,f i hi q,mul_zero,sub_zero]
  · intro i hi
    have z := h.ratio_rate g v ht (w t ht)
    apply ((j i hi).fun_sub (z.fun_mul (l i hi))).congr_deriv
    unfold cut comb
    rw [d.lin t ht _ _ _ _ hi]
    unfold mix
    ring

theorem Adapt.shift (u : Tail n m a R) : Adapt n a b F (m+1) P (cut m X Z) := by
  refine ⟨h.lower g w,?_,?_⟩
  · intro t ht
    obtain ⟨A,s,f,j⟩ := h.live t ht
    obtain ⟨C,r,l,q⟩ := g.live t ht
    refine ⟨_,s.combine d r (ratio m X Z t),?_,by rw [comb,j,q];rfl⟩
    intro i hi z
    have e : m ≤ i := le_trans (Nat.le_succ m) hi
    rw [comb,mix,l i e z,f i e z,u i hi z,mul_zero,sub_zero]
  · intro t ht
    obtain ⟨E,s,f,j⟩ := h.difference g d v w ht
    obtain ⟨C,r,l,q⟩ := g.live t ht
    refine ⟨_,s.combine d r (derivWithin (ratio m X Z) (Icc a b) t),?_,?_⟩
    · intro i hi z
      have e : m ≤ i := le_trans (Nat.le_succ m) hi
      rw [comb,mix,l i e z,f i e z,u i hi z,mul_zero,sub_zero]
    · intro i hi
      rw [comb,q]
      exact j i hi

end Chain

end

end ClosedSimilarity.ShapeMoments.Contact
