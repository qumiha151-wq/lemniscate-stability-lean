import SolitonClassification.Mirror.MarkedRun

/-! # Realizing an entire tail with prescribed signed winding and stress above any fixed bound -/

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

namespace Run
variable {σ a : ℝ} {n : ℕ} {P : ℕ → Journey} (h : Run σ a n P)
include h

theorem large : Tendsto (fun j => (P j).R) atTop atTop := by
  have e : Tendsto (fun j => (P j).ε) atTop (𝓝 0) := by
    apply (h.height.div_atTop span_large).congr'
    filter_upwards [h.index] with j v
    rw [Journey.ε,small,v]
  have d := tendsto_nhdsWithin_iff.mpr ⟨e,Eventually.of_forall fun j => (P j).ep⟩
  simpa only [Journey.R,one_div] using!
    Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.comp d)

theorem winds {N d : ℕ} (i : 0<N) (c : 0<d) (e : d*n=2*N) :
    ∀ᶠ j in atTop, ∀ M, M=j*d → Nat.Coprime N M → Wind σ N M d (P j) := by
  filter_upwards [h.index,h.angle] with j x y M m b
  refine ⟨h.sign,i,c,by rw [x,m],?_,b⟩
  rw [y,angleGoal]
  have v : (d:ℝ)*n=2*N := by exact_mod_cast e
  linear_combination σ*π*v

theorem laps {N d : ℕ} (i : 0<N) (c : 0<d) (e : d*n=2*N) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ M, M=j*d → Nat.Coprime N M →
      ∃ w : Wind σ N M d (P j), Marked σ N M w.actual ∧ B<w.actual.H ∧
        w.actual.SupportLap ((P j).length/w.actual.A) ∧
        w.actual.totalTurn ((P j).length/w.actual.A)=angleGoal σ n := by
  have t := (tendsto_pow_atTop (α:=ℝ) (by decide : (2:ℕ)≠0)).comp h.large
  filter_upwards [h.winds i c e,h.angle,t.eventually (eventually_gt_atTop B)] with j p v b M r s
  have w := p M r s
  exact ⟨w,w.marked,b.trans_le ((P j).peak_le _ _),(P j).support_period _ _,
    ((P j).lap_turn _ _).trans v⟩

end Run

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.large
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.laps
