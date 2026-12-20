import SolitonClassification.Ray.PhaseIdentity

/-! # A uniform floor all the way to the incoming layer -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

def floor := threshold q/z.R^4
def phase (t : ℝ) := liftPhase z.motion z.floor t

theorem floor_pos : 0 < z.floor := by
  have p := z.passage.mark.positive
  have r := z.pos
  unfold floor threshold
  positivity

def Clear (b : ℝ) := ∀ t ∈ Icc 0 b, z.floor < z.motion.w t

theorem early_floor {t : ℝ} (h : t ∈ Icc 0 (c/4)) : z.floor < z.motion.w t := by
  rw [Motion.w,z.motionW]
  apply lt_of_lt_of_le _ (z.passage.linear h)
  have p := z.floor_pos
  unfold floor at *
  linarith only [p,mul_nonneg z.passage.width.pos.le h.1,
    show 3*threshold q/z.R^4 = 3*(threshold q/z.R^4) by ring]

theorem clear_long (L q : ℝ) {c b : ℝ} (u : b < endTime) :
    ∃ H : ℝ, ∀ z : Run L q c, H ≤ z.R → z.Clear b := by
  apply uniform_on isCompact_Icc (fun z t => z.floor < z.motion.w t)
  intro y r Y W h t i s j v
  rcases i.1.eq_or_lt with a | a
  · have g := (y 0).passage.width.pos
    filter_upwards [v.eventually (gt_mem_nhds (show t < c/4 by rw [← a]; positivity))]
      with n k
    exact (y n).early_floor ⟨(j n).1,k.le⟩
  · have l := h.positive (show t ∈ Ioo 0 endTime from ⟨a,i.2.trans_lt u⟩)
    have m : Tendsto (fun n => (y n).floor) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp r).const_div_atTop _
    have p : Tendsto (fun n => (n,s n)) atTop (focus t) := tendsto_id.prodMk v
    have g := (h.conv.norm t).comp p
    have ev := m.eventually_lt g l
    exact ev

theorem exact_oval {b : ℝ} (j : 0 < b) (v : z.Clear b) (t) (i : t ∈ Icc 0 b) :
    M (z.phase t) = z.motion.m t ∧ V (z.phase t) = z.motion.v t :=
  lift_exact z.motion z.floor_pos j z.start_v.le v t i

theorem phase_d {b t : ℝ} (v : z.Clear b) (i : t ∈ Icc 0 b) :
    HasDerivAt z.phase (z.motion.clock t) t := by
  rw [← traffic_exact (v t i).le]
  exact lift_d z.motion z.floor_pos t
end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.clear_long
#print axioms ClosedSimilarity.Limits.Ray.Run.exact_oval
