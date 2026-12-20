import SolitonClassification.Mirror.CountedTail

/-! # Elapsed phase mass and signed orientation on a full lap -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace LongSeries
variable {δ : ℝ} {N : ℕ} {p : ℕ → Profile} {M : ℕ → ℕ} (v : LongSeries δ N p M)
include v

theorem mass : Tendsto (fun n => halfMass (p n) (M n)) atTop (𝓝 (elapsedAt (2*N) target)) := by
  have l := total_phase v.pos v.large (Eventually.of_forall fun n => ⟨v.long n,v.returns n⟩)
  have t := ((elapsed_c (2*N)).tendsto target).comp v.axes
  have i := (l.div_const 2).add t
  rw [zero_div,zero_add] at i
  apply i.congr'
  filter_upwards [v.index,v.number] with n h k
  simp only [Function.comp_apply,h,k,halfMass,span,elapsedAt]
  ring

theorem rotating {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) (e : Ellipse Y W)
    {L : ℝ} (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    {σ : ℝ} (h : Sign σ) (r : ∀ n, (p n).rotation=σ*N*(2*π)) :
    Ellipse.Signed Y W σ ∧ ratio Y=target := by
  have s := a.selected_ratio e l (fun n => (p n).lap) (fun _ => closed_return _) v.long
  obtain ⟨m,τ,k,u,_,w,_⟩ := a.rotation_law e l (fun n => (p n).lap) v.long
  have j : σ*N*(2*π)=τ*(m*π) := by
    apply tendsto_nhds_unique _ w
    simp_rw [full_turn,r]
    exact tendsto_const_nhds
  have c : σ=τ := by
    have i : (0:ℝ)<m := by exact_mod_cast k
    have t : (0:ℝ)≤N := Nat.cast_nonneg _
    rcases h with rfl|rfl <;> rcases u.1 with rfl|rfl <;> first | rfl | nlinarith [pi_pos]
  exact ⟨c.symm ▸ u,s⟩

end LongSeries

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.mass
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.rotating
