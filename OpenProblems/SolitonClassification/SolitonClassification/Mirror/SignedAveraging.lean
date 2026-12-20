import SolitonClassification.Mirror.OrientedFlight

/-! # A smooth family for both signs and every positive axis parameter -/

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

def Active (σ : ℝ) (N : ℕ) (S : Flights) (v : ℝ × ℝ) :=
  0<v.1 ∧ ContDiffAt ℝ ∞ S v ∧
  ∀ n : Index, (N:Index)≤n → Flight (data σ v) n (slice (S v) n)

theorem runs {σ a : ℝ} (h : Sign σ) (i : 0<a) (H : ℝ) :
    ∃ (N : ℕ) (S : Flights), ∀ᶠ v in 𝓝 (a,H), Active σ N S v := by
  have e : readFive.Solves Reflection.field Reflection.region ⊤ ((scales ∘ data σ) (a,H) ⊤)
      ((seeds ∘ data σ) (a,H) ⊤) (model σ a H) := model_solves h i H
  obtain ⟨N,S,_,k⟩ := e.averaging (q:=scales ∘ data σ) (x:=seeds ∘ data σ) (a:=(a,H))
    region_open field_cd (Eventually.of_forall fun _ => (scales_cd.comp (data_cd σ)).contDiffAt)
      (Eventually.of_forall fun _ => (seeds_cd.comp (data_cd σ)).contDiffAt)
  refine ⟨N,S,?_⟩
  filter_upwards [k,(continuous_fst.tendsto (a,H)).eventually (lt_mem_nhds i)]
    with v b y
  exact ⟨y,b.1,b.2⟩

variable {σ : ℝ} {N : ℕ} {S : Flights} {v : ℝ × ℝ}
    (p : Active σ N S v)
include p

theorem Active.limit (h : Sign σ) :
    slice (S v) ⊤ 1=signedOrbit σ v.1 v.2 :=
  (model_unique h p.1 (p.2.2 ⊤ le_top) (right_mem_Icc.mpr zero_le_one)).trans
    (model_end _ _ _)

theorem Active.horizontal (h : Sign σ) : sectionX S v ⊤=abscissa v.1 v.2 := by
  rw [sectionX,last_eq,p.limit h];rfl

theorem Active.x_cd : ContDiffAt ℝ ∞ (sectionX S) v :=
  (last getX).contDiff.contDiffAt.comp v p.2.1

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.runs
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Active.limit
