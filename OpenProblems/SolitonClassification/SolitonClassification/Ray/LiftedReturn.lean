import SolitonClassification.Ray.NoExtraTurn

/-! # Uniform real-angle convergence on positive compact subintervals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} {z : ℕ → Run L q c} {Y W : ℝ → ℂ}

theorem heading_limit {s : ℕ → ℝ} {t b : ℝ} (r : Tendsto (fun n => (z n).R) atTop atTop)
    (h : Departure (fun n => (z n).motion) Y W)
    (a : 0 < t) (u : t ≤ b) (k : b < endTime) (p : ∀ n, s n ∈ Icc 0 b)
    (l : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => (z n).heading (s n) - (z n).β) atTop (𝓝 π) := by
  obtain ⟨H,g⟩ := eventually_safe L q (z 0).passage.width.pos k
  have v := r.eventually (eventually_ge_atTop H)
  apply lift_convergence
  · filter_upwards [v] with n i
    have e := (z n).branch (b := s n) (fun y j =>
      g _ i y ⟨j.1,j.2.trans (p n).2⟩) (p n).1
    constructor <;> linarith only [e.1,e.2]
  · have w := h.incoming (fun _ j => h.positive ⟨j.1,j.2.trans_lt (u.trans_lt k)⟩) a
    have d : Tendsto (fun n => (n,s n)) atTop (focus t) := tendsto_id.prodMk l
    have b1 := (h.conv.direction (h.positive ⟨a,u.trans_lt k⟩)).comp d
    have b2 := b1.div (bearing_limit r h)
      (norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero))
    rw [w.1,neg_div,div_self (norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero))] at b2
    rw [spin_pi]
    apply b2.congr'
    filter_upwards [v] with n i
    change (z n).motion.e (s n) / spin (z n).β = _
    rw [← (z n).spin_heading (g _ i _ (p n)).1]
    exact (div_eq_iff (norm_ne_zero_iff.mp ((spin_unit _).trans_ne one_ne_zero))).mpr
      (spin_sub _ _).symm

theorem uniform_angle (L q c : ℝ) {a b ε : ℝ} (p : 0 < a) (k : b < endTime) (e : 0 < ε) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R → ∀ t ∈ Icc a b, |x.heading t - x.β - π| < ε := by
  apply uniform_on isCompact_Icc
  intro z r Y W h t i s j l
  have y := heading_limit r h (p.trans_le i.1) i.2 k
    (fun n => ⟨p.le.trans (j n).1,(j n).2⟩) l
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp y ε e

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.heading_limit
#print axioms ClosedSimilarity.Limits.Ray.Run.uniform_angle
