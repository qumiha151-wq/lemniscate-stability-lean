import SolitonClassification.MomentFields

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Every request is of the form |p| ≤ q. Each rational cap R
limits the position, derivatives, period, rates and Taylor remainder.
Arbitrarily large caps are allowed. -/
inductive Request (R : ℚ) : Row → Row → Prop
  | pos : Request R 0 (coeff .len - C R⁻¹)
  | unit (s : ℚ) :
      Request R (entry s .tx ^ 2 + entry s .ty ^ 2 - 1) 0
  | period (s : ℚ) (i : Slot) :
      Request R (entry (s+1) i - entry s i) 0
  | speed (s t : ℚ) (i : Slot) :
      Request R (entry t i - entry s i) (C (R*|t-s|))
  | taylor (s t : ℚ) (i : Slot) :
      Request R (entry t i - entry s i - C (t-s)*rhsRow s i) (C (R*(t-s)^2))

def rows (R : ℚ) : Set Row :=
  {u | ∃ p q, Request R p q ∧ (u=q+p ∨ u=q-p)}

variable {x : Key → ℝ} {R : ℚ}

theorem row_iff :
    (∀ p ∈ rows R, 0 ≤ value x p) ↔
      ∀ p q, Request R p q → |value x p| ≤ value x q := by
  constructor
  · intro h p q a
    have l := h _ ⟨p,q,a,Or.inl rfl⟩
    have r := h _ ⟨p,q,a,Or.inr rfl⟩
    rw [map_add] at l
    rw [map_sub] at r
    exact abs_le.mpr ⟨by linarith,sub_nonneg.mp r⟩
  · rintro h u ⟨p,q,a,rfl|rfl⟩
    · rw [map_add]
      linarith [(abs_le.mp (h p q a)).1]
    · rw [map_sub]
      exact sub_nonneg.mpr (abs_le.mp (h p q a)).2

/-- The decoded rational sample inequalities, before taking any limit. -/
structure Trace (R : ℚ) (x : Key → ℝ) : Prop where
  bound : ∀ i, |x i| ≤ (R:ℝ)
  lower : (R:ℝ)⁻¹ ≤ parameters x .len
  unit : ∀ s, atTime x s .tx ^ 2 + atTime x s .ty ^ 2 = 1
  per : ∀ s i, atTime x (s+1) i = atTime x s i
  speed : ∀ s t i, |atTime x t i - atTime x s i| ≤ (R:ℝ)*|(t:ℝ)-s|
  remainder : ∀ s t i, |atTime x t i - atTime x s i -
    ((t:ℝ)-s)*rhs (parameters x) (atTime x s) i| ≤ (R:ℝ)*((t:ℝ)-s)^2

theorem trace_iff : Feasible R (rows R) x ↔ Trace R x := by
  unfold Feasible
  rw [row_iff]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,?_,fun s => ?_,fun s i => ?_,fun s t i => ?_,fun s t i => ?_⟩
    · simpa [sub_nonneg] using h _ _ .pos
    · simpa [abs_nonpos_iff,sub_eq_zero] using h _ _ (.unit s)
    · simpa [abs_nonpos_iff,sub_eq_zero] using h _ _ (.period s i)
    · simpa using h _ _ (.speed s t i)
    · simpa using h _ _ (.taylor s t i)
  · intro d
    refine ⟨d.bound,?_⟩
    intro p q req
    cases req with
    | pos => simpa [sub_nonneg] using d.lower
    | unit s => simp [d.unit s]
    | period s i => simp [d.per s i]
    | speed s t i => simpa using d.speed s t i
    | taylor s t i => simpa using d.remainder s t i

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.row_iff
#print axioms ClosedSimilarity.ShapeMoments.trace_iff
