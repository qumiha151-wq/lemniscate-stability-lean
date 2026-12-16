import SolitonClassification.MomentBox

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)}

/-- Each row is a rational linear equation or inequality in at most
three moment coordinates. The set S specifies the input polynomials. -/
inductive Rule (R : ℚ) (S : Set (Poly ι)) where
  | add (p q : Poly ι)
  | scale (q : ℚ) (p : Poly ι)
  | unit
  | square (m : Poly ι) (hm : Mask R m) (p : Poly ι)
  | test (m : Poly ι) (hm : Mask R m) (p : Poly ι) (hp : p ∈ S)

def Rule.sat : Rule R S → Set (Table ι)
  | .add p q => {f | f (p+q) = f p+f q}
  | .scale r p => {f | f (r • p) = (r:ℝ) * f p}
  | .unit => {f | f 1 = 1}
  | .square m _ p => {f | 0 ≤ f (m*(p*p))}
  | .test m _ p _ => {f | 0 ≤ f (m*p)}

theorem Rule.closed (r : Rule R S) : IsClosed r.sat := by
  cases r <;> simp only [sat]
  all_goals first | exact isClosed_eq (by fun_prop) (by fun_prop)
                  | exact isClosed_le continuous_const (by fun_prop)

theorem all_rows (f : Table ι) : f ∈ base R S ↔ ∀ r : Rule R S, f ∈ r.sat := by
  rw [base_iff]
  constructor
  · rintro ⟨a,b,c,d,e⟩ r
    cases r
    · exact a _ _
    · exact b _ _
    · exact c
    · rename_i m hm p
      exact d _ hm _
    · rename_i m hm p hp
      exact e _ hm _ hp
  · intro u
    exact ⟨fun p q => u (.add p q),fun r p => u (.scale r p),u .unit,
      fun m h p => u (.square m h p),fun m h p g => u (.test m h p g)⟩

theorem compact_rows {K : Set (Table ι)} (k : IsCompact K) :
    (∃ f∈K, f ∈ base R S) ↔
      ∀ J : Finset (Rule R S), ∃ f∈K, ∀ r∈J, f ∈ r.sat := by
  constructor
  · rintro ⟨f,h,g⟩ J
    exact ⟨f,h,fun r _ => (all_rows f).mp g r⟩
  · intro h
    by_contra empty
    have z : K ∩ ⋂ r : Rule R S, r.sat = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro f ⟨w,g⟩
      exact empty ⟨f,w,(all_rows f).mpr (mem_iInter.mp g)⟩
    obtain ⟨J,q⟩ := k.elim_finite_subfamily_closed _ Rule.closed z
    obtain ⟨f,hf,e⟩ := h J
    have m : f ∈ K ∩ ⋂ r∈J, r.sat := ⟨hf,mem_iInter₂.mpr e⟩
    rw [q] at m
    exact m

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.all_rows
#print axioms ClosedSimilarity.ShapeMoments.compact_rows
