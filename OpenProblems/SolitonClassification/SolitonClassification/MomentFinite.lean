import SolitonClassification.MomentSize
import SolitonClassification.MomentRule
import SolitonClassification.MomentShadow

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι α : Type*} {R : ℚ} {S : Set (Poly ι)}

open scoped Classical

def Rule.scope : Rule R S → Finset (Poly ι)
  | .add p q => {p+q,p,q}
  | .scale r p => {r • p,p}
  | .unit => {1}
  | .square m _ p => {m*(p*p)}
  | .test m _ p _ => {m*p}

theorem Rule.congr {r : Rule R S} {f g : Table ι} (h : f ∈ r.sat)
    (e : ∀ p ∈ r.scope, f p=g p) : g ∈ r.sat := by
  cases r <;> simp only [sat,mem_ofPred_eq] at h ⊢
  · rw [←e _ (by simp [scope]),←e _ (by simp [scope]),←e _ (by simp [scope])]
    exact h
  · rw [←e _ (by simp [scope]),←e _ (by simp [scope])]
    exact h
  all_goals rw [←e _ (by simp [scope])]; exact h

variable [Fintype α]

/-- Each level uses only the named finite list of unknowns. Extra rows
may involve monomials of arbitrary degree or arbitrarily many times. -/
def used (p : α → Poly ι) (J : Finset (Rule R S)) : Finset (Poly ι) :=
  (Finset.univ.image p ∪ Finset.univ.image (fun i => p i * p i)) ∪ J.biUnion Rule.scope

def pad (U : Finset (Poly ι)) (f : U → ℝ) : Table ι :=
  fun p => if h : p ∈ U then f ⟨p,h⟩ else 0

def level (B : Poly ι → ℚ) (p : α → Poly ι) (J : Finset (Rule R S)) : Set (Option α → ℝ) :=
  {y | ∃ f : (used p J) → ℝ, (∀ u, |f u| ≤ (B u:ℝ)) ∧
    (∀ r∈J, pad (used p J) f ∈ r.sat) ∧ lift p (pad (used p J) f)=y}

theorem level_iff {B : Poly ι → ℚ} (hB : ∀ q, 0≤B q) {y : Option α → ℝ}
    (p : α → Poly ι) (J : Finset (Rule R S)) :
    y ∈ level B p J ↔ ∃ f∈box B, lift p f=y ∧ ∀ r∈J, f∈r.sat := by
  constructor
  · rintro ⟨f,d,c,h⟩
    refine ⟨_,?_,h,c⟩
    intro q _
    apply abs_le.mp
    dsimp only [pad]
    split
    · rename_i m
      exact d ⟨q,m⟩
    · rw [abs_zero]
      exact Rat.cast_nonneg.mpr (hB q)
  · rintro ⟨g,d,rfl,c⟩
    let f : used p J → ℝ := fun q => g q
    have e (q) (hq : q ∈ used p J) : g q = pad (used p J) f q := by
      simp [pad,hq,f]
    refine ⟨f,fun q => abs_le.mpr (d q (mem_univ _)),?_,?_⟩
    · intro r hr
      exact Rule.congr (c r hr) (fun q hq => e q
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,hr,hq⟩)))
    · funext i
      cases i with
      | some j =>
        exact (e _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).symm
      | none =>
        exact Finset.sum_congr rfl (fun j _ => (e _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
            (fun i => p i*p i) (Finset.mem_univ j))))).symm)

theorem finite_body {B : Poly ι → ℚ} (hB : ∀ q, Size R q (B q)) (hr : 0<R)
    (S : Set (Poly ι)) (p : α → Poly ι) :
    body R S p = ⋂ J : Finset (Rule R S), level B p J := by
  ext y
  have k : IsCompact (box B ∩ {f | lift p f=y}) :=
    (box_compact B).inter_right (isClosed_eq (lift_continuous p) continuous_const)
  rw [mem_iInter]
  constructor
  · rintro ⟨f,d,rfl⟩ J
    exact (level_iff (fun q => ((hB q).bound hr).1) _ _).mpr
      ⟨f,base_in_box hB hr S d,rfl,fun r _ => (all_rows f).mp d r⟩
  · intro h
    have t : ∃ f∈(box B ∩ {g | lift p g=y}), f ∈ base R S := by
      apply (compact_rows k).mpr
      intro J
      obtain ⟨f,d,e,c⟩ := (level_iff (fun q => ((hB q).bound hr).1) _ _).mp (h J)
      exact ⟨f,⟨d,e⟩,c⟩
    obtain ⟨f,⟨_,e⟩,d⟩ := t
    exact ⟨f,d,e⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Rule.congr
#print axioms ClosedSimilarity.ShapeMoments.level_iff
#print axioms ClosedSimilarity.ShapeMoments.finite_body
