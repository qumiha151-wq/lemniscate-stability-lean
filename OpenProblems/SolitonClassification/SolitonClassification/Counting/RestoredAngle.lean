import SolitonClassification.Counting.PhysicalSpeed

/-! # Cancellation of the rigid factors and exact recovery of the physical sine. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

open LocalArc

variable {s : Series} {θ : ℝ} {a d b e β x y : ℕ → ℝ} {z : Frame}

theorem unit_frame {p : Profile} (g : p.slow.Chart) (a β : ℝ) :
    ‖align p β*rigid p a‖=1 := by
  rw [align,rigid,norm_mul,norm_div,norm_mul,norm_mul,spin_unit,spin_unit,
    Complex.norm_conj,p.slow.e_unit (g.live _),mul_one,mul_one,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (generator_ne p))]

def sineAt (p : Profile) (u v : ℝ) := |wedge (p.T u) (p.T v)|

def sine (s : Series) (d e : ℕ → ℝ) (n : ℕ) (x y : ℝ) :=
  sineAt (s.p n) (arclength (s.g n) (arcTime (s.p n) (d n) x))
    (arclength (s.g n) (arcTime (s.p n) (e n) (-y)))

theorem angle_exact (k : Zero θ) {n : ℕ} (p : rigid (s.p n) (a n)=rigid (s.p n) (b n))
    (x y : ℝ) :
    |determinant (s.leftArc θ a d n) (Series.reverse (s.rightArc θ a d b e) n) x y x y| =
      |s.speedAt d n x*s.speedAt e n (-y)| *sine s d e n x y := by
  unfold leftArc rightArc Series.reverse lane
  rw [reset_sign,graph_det (zoom_tangent ..) (zoom_tangent ..),p,wedge_transport,
    unit_frame (s.g n),one_pow,mul_one,abs_mul,abs_neg,
    show |atPhase vW θ|=1 by rcases k.unit with i|i <;> simp [i],one_mul,abs_mul]
  rfl

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.angle_exact
