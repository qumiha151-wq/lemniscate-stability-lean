import SolitonClassification.Ray.RadialExit

/-! # Radial shooting with any finite number of further equations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open Cube

def marked {X : Type} (c d R : X → ℝ) (K : Set X) (L q : ℝ) :=
  {t | t ∈ K ∧ Mark (family (c t) (d t)) L (R t) q}

namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem shoot {ι : Type} [Fintype ι] {l r : Space ι} (w : l ≤ r) (key : ι)
    {c d R : Space ι → ℝ} (u : Continuous c) (v : Continuous d) (p : Continuous R)
    (box : ∀ t ∈ Icc l r, |c t| ≤ a ∧ |d t| ≤ a/1000 ∧ L ≤ R t ∧ limitTime L a q < R t)
    (lo : ∀ t ∈ Icc l r, t key = l key → c t = -a)
    (hi : ∀ t ∈ Icc l r, t key = r key → c t = a)
    (F : Space ι → Space ι)
    (cont : ∀ i, i ≠ key → ContinuousOn (fun t => F t i) (marked c d R (Icc l r) L q))
    (lower : ∀ t ∈ marked c d R (Icc l r) L q, ∀ i, i ≠ key → t i = l i → F t i ≤ 0)
    (upper : ∀ t ∈ marked c d R (Icc l r) L q, ∀ i, i ≠ key → t i = r i → 0 ≤ F t i) :
    ∃ t ∈ marked c d R (Icc l r) L q, ∀ i, i ≠ key → F t i = 0 := by
  have g := b.regular isCompact_Icc u v p
    (fun t e => ⟨(box t e).1,(box t e).2.1,(box t e).2.2.1⟩)
  have sub : Window.target (guide c d) L (2*q) R (Icc l r) q ⊆ marked c d R (Icc l r) L q :=
    fun t h => ⟨h.1,b.target (fun t j => ⟨(box t j).1,(box t j).2.1⟩) t h⟩
  have hq : |q| < 2*q := by rw [abs_of_pos b.pos]; linarith [b.pos]
  obtain ⟨t,h,i⟩ := Window.shooting w key g hq (by
    intro t e f s h
    obtain ⟨k,j,_,y⟩ := box t e
    have m := b.side (σ := -1) (by norm_num) (by rw [lo t e f];ring) k j y h
    linarith only [m,b.pos]) (by
    intro t e f s h
    obtain ⟨k,j,_,y⟩ := box t e
    have m := b.side (σ := 1) (by norm_num) (by rw [hi t e f];ring) k j y h
    linarith only [m,b.pos]) F (fun i j => (cont i j).mono sub)
    (fun t h => lower t (sub h)) (fun t h => upper t (sub h))
  exact ⟨t,sub h,i⟩

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.shoot
