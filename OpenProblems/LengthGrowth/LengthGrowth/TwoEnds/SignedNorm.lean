import LengthGrowth.TwoEnds.ReflectedVariation

/-! # Splitting the actual Sobolev norm on a signed interval into the two outward coordinates -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

open LengthGrowth.Inflections
variable {u v : ℝ → ℝ}

variable {d : LowJet} {g : H}

def segmentCost (m l : ℝ) (u : ℝ → ℝ) := ∫ x in (-m)..l, (u x)^2

def segmentH2 (m l : ℝ) (u : ℝ → ℝ) :=
  Real.sqrt (segmentCost m l u + segmentCost m l (deriv u) + segmentCost m l (deriv (deriv u)))

theorem split_cost {f g : ℝ → ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (i : IntervalIntegrable (fun x => (f x)^2) volume 0 m)
    (j : IntervalIntegrable (fun x => (g x)^2) volume 0 l)
    (r : ∀ x, 0 ≤ x → (u (-x))^2 = (f x)^2)
    (s : ∀ x, 0 ≤ x → (u x)^2 = (g x)^2) :
    IntervalIntegrable (fun x => (u x)^2) volume (-m) l ∧
      segmentCost m l u = squareCost m f + squareCost l g := by
  have e : EqOn (fun x => (f (-x))^2) (fun x => (u x)^2) (uIcc (-m) 0) := by
    rw [uIcc_of_le (neg_nonpos.mpr hm)]
    intro x hx
    simpa using (r (-x) (neg_nonneg.mpr hx.2)).symm
  have k : EqOn (fun x => (g x)^2) (fun x => (u x)^2) (uIcc 0 l) := by
    rw [uIcc_of_le hl]
    exact fun x hx => (s x hx.1).symm
  have t : IntervalIntegrable (fun x => (f (-x))^2) volume (-m) 0 := by
    simpa only [zero_sub,neg_zero] using (i.comp_sub_left 0).symm
  have p := t.congr (e.mono uIoc_subset_uIcc)
  have q := j.congr (k.mono uIoc_subset_uIcc)
  refine ⟨p.trans q,?_⟩
  rw [segmentCost,← intervalIntegral.integral_add_adjacent_intervals p q,
    ← intervalIntegral.integral_congr e,← intervalIntegral.integral_congr k,
    intervalIntegral.integral_comp_neg (fun x => (f x)^2),neg_zero,neg_neg]
  rfl

theorem split_continuous (hm : 0 ≤ m) (hl : 0 ≤ l) (h : Continuous u) :
    segmentCost m l u = squareCost m (reverseV u) + squareCost l u := by
  have b : Continuous (reverseV u) := h.comp continuous_id.neg
  exact (split_cost hm hl ((b.pow 2).intervalIntegrable _ _) ((h.pow 2).intervalIntegrable _ _)
    (fun _ _ => rfl) (fun _ _ => rfl)).2

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.split_cost
#print axioms LengthGrowth.TwoEnds.Cut.split_continuous
