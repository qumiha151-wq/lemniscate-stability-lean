import SolitonClassification.Contact.Images
import SolitonClassification.Contact.Global

/-! Exact identification by arbitrary finite samples in a normalized length class. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

open Shooting Images
variable {C L M A : ℝ} {n : ℕ} {S T F : Set ℂ} {p q : Quad}

theorem Presented.positive (d : Presented L S) : 0<L := by
  obtain ⟨Z,rfl,_⟩ := d.draw
  exact Z.length_pos

theorem Presented.sample (d : Presented L S) (k : ℕ) :
    ∃ F : Set ℂ, F ⊆ S ∧ F.encard = ↑k := by
  obtain ⟨Z,rfl,rfl⟩ := d.draw
  apply exists_subset_encard_eq
  rw [(infinite_image Z.reg).encard_eq]
  exact le_top

theorem Universal.mono (u : Universal C n) (l : 0<L) (m : 0<M) (r : L≤A) (s : M≤A) :
    budget C n L M ≤ budget C n A A := by
  unfold budget
  have k {x : ℝ} (h : 0<x) (w : x≤A) : ⌊C*x^2⌋₊+1 ≤ ⌊C*A^2⌋₊+1 :=
    Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h.le w 2) u.positive.le)) _
  exact Nat.mul_le_mul (k l r) (Nat.mul_le_mul_right _ (k m s))

/-- A single similarity fitting the sample must fit the entire image. -/
theorem Universal.force (u : Universal C n) (d : Presented L S) (f : Presented M T)
    (e : F ⊆ S) (h : (↑(budget C n L M):ℕ∞) < F.encard)
    (j : Bool) {a : ℂ} (b : ℂ) (v : a≠0) (w : sim j a b '' F ⊆ T) :
    T = sim j a b '' S := by
  by_contra t
  have k := u.distinct (d.copy (T:=sim j a b '' S) ⟨j,a,b,v,rfl⟩) f (Ne.symm t)
  have r : Function.Injective (sim j a b) :=
    Function.LeftInverse.injective (fun z => inverse_sim j b z v)
  have m : sim j a b '' F ⊆ (sim j a b '' S ∩ T) := subset_inter (image_mono e) w
  apply not_le.mpr h
  rw [←r.encard_image F]
  exact (encard_mono m).trans k

def Fits (F T : Set ℂ) := ∃ (j : Bool) (a b : ℂ), a≠0 ∧ sim j a b '' F ⊆ T

theorem Universal.matching (u : Universal C n) (d : Presented L S) (f : Presented M T)
    (e : F ⊆ S) (h : (↑(budget C n L M):ℕ∞) < F.encard) :
    Related S T ↔ Fits F T := by
  constructor
  · rintro ⟨j,a,b,v,rfl⟩
    exact ⟨j,a,b,v,image_mono e⟩
  · rintro ⟨j,a,b,v,w⟩
    exact ⟨j,a,b,v,u.force d f e h j b v w⟩

theorem Universal.identify (u : Universal C n) (d : Presented L S) (f : Presented M T)
    (r : L≤A) (s : M≤A) (e : F ⊆ S) (h : (↑(budget C n A A):ℕ∞) < F.encard)
    (a : ImageCode q S) (b : ImageCode p T) :
    q = p ↔ Fits F T := by
  have k : (↑(budget C n L M):ℕ∞) ≤ ↑(budget C n A A) := by
    exact_mod_cast u.mono d.positive f.positive r s
  rw [←same_code a b]
  exact u.matching d f e (lt_of_le_of_lt k h)

end

section

open Shooting Images

/-- A bounded normalized length is required of just one presentation.
There is no restriction on the scale of the displayed set. -/
def Class (A : ℝ) (S : Set ℂ) := ∃ L, Presented L S ∧ L≤A

theorem classes (S : Set ℂ) : realized S ↔ ∃ A, Class A S := by
  rw [realized_iff]
  exact ⟨fun ⟨L,h⟩ => ⟨L,L,h,le_rfl⟩,fun ⟨_,L,h,_⟩ => ⟨L,h⟩⟩

theorem oscillation {m : Marked} (h : m.Anchored) (w : m.Reduced) :
    ∃ s t, (∀ x, m.curve.k t ≤ m.curve.k x ∧ m.curve.k x ≤ m.curve.k s) ∧
      16*|m.rot| ≤ (m.curve.k s-m.curve.k t)*m.curve.period := by
  have c := continuous_iff_continuousAt.mpr fun t => (m.curve.dk t).continuousAt
  have l := m.curve.period_pos
  obtain ⟨s,v⟩ := cycle_top l m.curve.periodic_k c
  obtain ⟨t,u⟩ := cycle_top l (f:=fun x => -m.curve.k x)
    (fun x => by simp only [m.curve.periodic_k x]) c.neg
  refine ⟨s,t,fun x => ⟨neg_le_neg_iff.mp (u x),v x⟩,?_⟩
  rcases (v t).eq_or_lt with e|e
  · have r : m.FlatBend := fun x => by linarith only [v x,u x,v 0,u 0,e]
    rw [w r,e]
    simp
  have i := spin (r:=(m.curve.k s+m.curve.k t)/2) h w (half_pos (sub_pos.mpr e)) (fun x => by
    apply abs_le.mpr
    constructor <;> linarith only [v x,u x])
  linarith only [i]

/-- Any sample with more than the stated number of distinct points
determines the whole picture among the members of its length class.
All similarities, including orientation reversals, are allowed. -/
theorem finite_identification :
      (∀ {L M S T}, Presented L S → Presented M T → S≠T →
        (S ∩ T).encard ≤ (↑(budget 16 13 L M):ℕ∞)) ∧
      (∀ {L q}, Primitive q L →
        (pairs (point q) L).encard ≤ (↑(budget 16 13 L L):ℕ∞)) ∧
      ∀ {A S}, Class A S →
        (∃ F : Set ℂ, F ⊆ S ∧ F.encard = ↑(budget 16 13 A A + 1)) ∧
        ∀ {F : Set ℂ}, F ⊆ S → (↑(budget 16 13 A A):ℕ∞) < F.encard →
        ∀ {T}, Class A T →
          (F ⊆ T ↔ S=T) ∧
          (Related S T ↔ Fits F T) ∧
          (∀ {p q}, ImageCode q S → ImageCode p T → (q=p ↔ Fits F T)) := by
  have u := explicit
  refine ⟨fun d f t => u.distinct d f t,fun d => u.primitive d,?_⟩
  rintro A S ⟨L,d,r⟩
  refine ⟨d.sample (budget 16 13 A A + 1),?_⟩
  rintro F e h T ⟨M,f,s⟩
  have k : (↑(budget 16 13 L M):ℕ∞) ≤ ↑(budget 16 13 A A) := by
    exact_mod_cast u.mono d.positive f.positive r s
  have t := lt_of_le_of_lt k h
  refine ⟨⟨?_,fun j => j ▸ e⟩,u.matching d f e t,fun a b => u.identify d f r s e h a b⟩
  intro v
  by_contra j
  exact (not_le.mpr t) ((encard_mono (subset_inter e v)).trans (u.distinct d f j))

end

section

open Shooting Images

variable {S T F : Set ℂ} {A : ℝ} {e f : ℕ}

/-- Allow two different sets of outliers. The retained samples are exact. -/
theorem outliers (d : Class A S) (g : Class A T)
    (s : (F \ S).encard ≤ ↑e) (t : (F \ T).encard ≤ ↑f)
    (m : (↑(budget 16 13 A A+e+f):ℕ∞) < F.encard) : S=T := by
  obtain ⟨L,u,r⟩ := d
  obtain ⟨M,v,p⟩ := g
  by_contra h
  have k : (↑(budget 16 13 L M):ℕ∞) ≤ ↑(budget 16 13 A A) := by
    exact_mod_cast explicit.mono u.positive v.positive r p
  have w : F ⊆ (S ∩ T) ∪ (F \ S) ∪ (F \ T) := by
    intro z hz
    by_cases i : z∈S
    · by_cases j : z∈T
      · exact Or.inl (Or.inl ⟨i,j⟩)
      · exact Or.inr ⟨hz,j⟩
    · exact Or.inl (Or.inr ⟨hz,i⟩)
  apply (not_le.mpr m)
  rw [Nat.cast_add,Nat.cast_add]
  apply (encard_mono w).trans
  apply (encard_union_le _ _).trans
  exact add_le_add ((encard_union_le _ _).trans
    (add_le_add ((explicit.distinct u v h).trans k) s)) t

theorem unique_with_outliers (d : Class A S)
    (s : (F \ S).encard ≤ ↑e) (m : (↑(budget 16 13 A A+2*e):ℕ∞) < F.encard) :
    ∃! T, Class A T ∧ (F \ T).encard ≤ ↑e := by
  rw [two_mul,←add_assoc] at m
  exact ⟨_,⟨d,s⟩,fun _ h => outliers h.1 d h.2 s m⟩

end

end ClosedSimilarity.ShapeMoments.Contact

#print axioms ClosedSimilarity.ShapeMoments.Contact.round_trip
#print axioms ClosedSimilarity.ShapeMoments.Contact.oscillation
#print axioms ClosedSimilarity.ShapeMoments.Contact.load
#print axioms ClosedSimilarity.ShapeMoments.Contact.pitch
#print axioms ClosedSimilarity.ShapeMoments.Contact.along
#print axioms ClosedSimilarity.ShapeMoments.Contact.across
#print axioms ClosedSimilarity.ShapeMoments.Contact.quadratic
#print axioms ClosedSimilarity.ShapeMoments.Contact.Observation.window
#print axioms ClosedSimilarity.ShapeMoments.Contact.universal
#print axioms ClosedSimilarity.ShapeMoments.Contact.Chain.Law.disconjugate
#print axioms ClosedSimilarity.ShapeMoments.Contact.Explicit.Data.relation
#print axioms ClosedSimilarity.ShapeMoments.Contact.Explicit.State.fourteen
#print axioms ClosedSimilarity.ShapeMoments.Contact.Patch.thirteen
#print axioms ClosedSimilarity.ShapeMoments.Contact.explicit
#print axioms ClosedSimilarity.ShapeMoments.Contact.Universal.primitive
#print axioms ClosedSimilarity.ShapeMoments.Contact.Universal.distinct
#print axioms ClosedSimilarity.ShapeMoments.Contact.Universal.force
#print axioms ClosedSimilarity.ShapeMoments.Contact.Universal.identify
#print axioms ClosedSimilarity.ShapeMoments.Contact.finite_identification
#print axioms ClosedSimilarity.ShapeMoments.Contact.unique_with_outliers
