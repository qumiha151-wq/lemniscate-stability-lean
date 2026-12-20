import LengthGrowth.Inflections.NegativeCut

/-! # A three-zero criterion with no centering or symmetry of the perturbation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L δ ε : ℝ}

/-- Ordered roots and crossing directions on an arbitrary interval. -/
def Three (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ r s t, a < r ∧ r < s ∧ s < t ∧ t < b ∧ 0 < g r ∧ g s < 0 ∧ 0 < g t ∧
    ∀ x ∈ Icc a b, f x = 0 ↔ x = r ∨ x = s ∨ x = t

theorem central_crossing (u : ∀ x, HasDerivAt f (g x) x) (d : 0 < δ)
    (p : 0 < f (-δ)) (q : f δ < 0)
    (h : ∀ x ∈ Icc (-δ) δ, f x = 0 → g x < 0) :
    ∃ s ∈ Ioo (-δ) δ, g s < 0 ∧ ∀ x ∈ Icc (-δ) δ, f x = 0 ↔ x = s := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (u x).continuousAt
  obtain ⟨s,i,m⟩ := intermediate_value_Icc' (by linarith : -δ ≤ δ) c.continuousOn
    (show (0:ℝ) ∈ Icc (f δ) (f (-δ)) from ⟨q.le,p.le⟩)
  have r : s ∈ Ioo (-δ) δ :=
    ⟨i.1.lt_of_ne (fun e => p.ne' ((congrArg f e).trans m)),
      i.2.lt_of_ne (fun e => q.ne ((congrArg f e.symm).trans m))⟩
  have impossible {y z} (a : -δ ≤ y) (b : z ≤ δ) (v : f y = 0) (w : f z = 0)
      (j : y < z) : False := by
    apply no_two_up j c.neg (by simp [v]) (by simp [w])
    intro x k hx
    exact ⟨-g x,neg_pos.mpr (h x ⟨a.trans k.1,k.2.trans b⟩ (neg_eq_zero.mp hx)),(u x).neg⟩
  exact ⟨s,r,h s i m,fun x j => ⟨fun e => le_antisymm
    (not_lt.mp (impossible i.1 j.2 m e)) (not_lt.mp (impossible j.1 i.2 e m)),by
      rintro rfl; exact m⟩⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.central_crossing
