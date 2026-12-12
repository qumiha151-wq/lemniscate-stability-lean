import LengthGrowth.ActualFlow.ReadSource
import Mathlib.Topology.MetricSpace.Contracting

/-! Conditional closure of the moving-interval equation. The nonlinear
forcing map and its contraction estimates are hypotheses. Uniqueness
is restricted to fixed points of that map in the specified norm ball. -/

noncomputable section
open Metric MeasureTheory Set Filter
open scoped NNReal
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

/-- A Lipschitz estimate on the ball and the image of zero suffice. -/
theorem closed_contract {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (G : X → X) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hc' : c < 1)
    (hzero : ‖G 0‖ ≤ (1-c)*r)
    (hlip : ∀ g j, ‖g‖ ≤ r → ‖j‖ ≤ r → ‖G g - G j‖ ≤ c * ‖g-j‖) :
    ∃! g, ‖g‖ ≤ r ∧ G g = g := by
  let S := closedBall (0 : X) r
  have hs (g : X) : g ∈ S ↔ ‖g‖ ≤ r := by unfold S; rw [mem_closedBall, dist_zero_right]
  have h₀ : 0 ∈ S := mem_closedBall_self hr.le
  have hmap : MapsTo G S S := by
    intro g hg
    have hn := (hs g).mp hg
    have h := hlip g 0 hn ((hs 0).mp h₀)
    rw [sub_zero] at h
    apply (hs _).mpr
    calc
      ‖G g‖ ≤ ‖G g - G 0‖ + ‖G 0‖ := norm_le_norm_sub_add _ _
      _ ≤ c*r + (1-c)*r := add_le_add (h.trans (mul_le_mul_of_nonneg_left hn hc)) hzero
      _ = r := by ring
  let q : ℝ≥0 := ⟨c,hc⟩
  have hcon : ContractingWith q (hmap.restrict G S S) := by
    refine ⟨hc', LipschitzWith.of_dist_le_mul ?_⟩
    intro g j
    change dist (G g) (G j) ≤ c * dist (g : X) (j : X)
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip _ _ ((hs _).mp g.property) ((hs _).mp j.property)
  obtain ⟨g,hg,hfix,_⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmap h₀
    (edist_ne_top _ _)
  refine ⟨g, ⟨(hs _).mp hg,hfix⟩, ?_⟩
  intro j hj
  have h := hlip j g hj.1 ((hs _).mp hg)
  rw [hj.2,hfix.eq] at h
  by_contra hne
  exact (not_lt.mpr h) (by simpa only [one_mul] using
    mul_lt_mul_of_pos_right hc' (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
    (S : ReadFamily a R D η K M N J ρ F T)

/-- Closure for a fixed point of a given load map. This includes the initial
curve of the actual continuous representative. -/
theorem contract (ha : Matching.Front a) (G : Forcing → Forcing) {r c : ℝ}
    (hr : 0 < r) (hradius : Real.sqrt R * r ≤ readRadius D a.w η K M N J ρ / 2)
    (hc : 0 ≤ c) (hc' : c < 1)
    (hmatch : ∀ g : Forcing, ‖g‖ ≤ r → readMatches R a.w η (G g) (S.source g))
    (hzero : ‖G 0‖ ≤ (1-c)*r)
    (hlip : ∀ g j, ‖g‖ ≤ r → ‖j‖ ≤ r → ‖G g - G j‖ ≤ c * ‖g-j‖) :
    ∃! g : Forcing, ‖g‖ ≤ r ∧ G g = g ∧ readBall a R D η K M N J ρ g ∧
      readPDE a R (S.u g) (S.q g) (S.source g) ∧
      LengthLaw a R (S.u g) (S.offset g) ∧
      ReadSolution R a.w (S.init.P.pathJet g) (S.q g) ∧
      let k := truncated a R + S.u g 0
      ContDiff ℝ 1 k ∧ k =ᵐ[endMeasure R] S.init.P.initialK g ∧
      (∫ x in (0:ℝ)..R, k x) = (∫ x in (0:ℝ)..R, truncated a R x) ∧
      position R k = 0 ∧ Nonempty (InitialLoop R k) := by
  obtain ⟨g,⟨hg,he⟩,hu⟩ := closed_contract G hr hc hc' hzero hlip
  have hb : readBall a R D η K M N J ρ g :=
    (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans hradius
  have hm := hmatch g hg
  rw [he] at hm
  exact ⟨g, ⟨hg,he,hb,(S.nonlinear_iff ha g).mpr hm,S.law hb,S.spatial g,S.initial hb⟩,
    fun j hj => hu j ⟨hj.1,hj.2.1⟩⟩

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.closed_contract
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.contract
