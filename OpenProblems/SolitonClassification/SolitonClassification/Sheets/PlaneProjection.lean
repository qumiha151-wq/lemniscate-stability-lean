import SolitonClassification.Sheets.WindowSolution

/-! # Recover the actual plane image in fixed coordinates -/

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
def draw (z : Frame) : ℂ :=
  ((z.1.1.1:ℂ)+(z.1.1.2:ℂ)*Complex.I)*(√z.1.2:ℝ)*spin z.2

def rigid (p : Profile) (a : ℝ) := p.D*conj (p.slow.e 0)*spin (-a)

theorem rigid_ne (p : Profile) (a : ℝ) : rigid p a≠0 := by
  have k : p.D≠0 := by
    intro h
    have q := congrArg Complex.re h
    simp [Profile.D] at q
    exact p.ap.ne' q
  have f : p.slow.e 0≠0 := norm_ne_zero_iff.mp (by rw [peak_direction];norm_num)
  exact mul_ne_zero (mul_ne_zero k ((map_ne_zero _).mpr f)) (norm_ne_zero_iff.mp
    (by rw [spin_unit];norm_num))

variable {p : Profile} (g : p.slow.Chart)

theorem frame_read (a s : ℝ) :
    draw (frameAt g a s)=rigid p a*p.slow.Y (g.time s) := by
  let t := g.time s
  have u : (↑(p.along t/√(p.slow.w t)):ℂ)+↑(p.across t/√(p.slow.w t))*Complex.I=
      (p.D*p.slow.Y t*conj (p.slow.e t))/(√(p.slow.w t):ℝ) := by
    rw [←p.load_eq_frame (g.live t),add_div,Complex.ofReal_div,Complex.ofReal_div,div_mul_eq_mul_div]
  have j : (↑(√(p.slow.w t)):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (g.live t)).ne'
  simp only [draw,frameAt,body_formula,Profile.exact_lift]
  rw [u,div_mul_cancel₀ _ j,p.direction_sub (g.live 0) (g.live t),map_mul,
    sub_eq_add_neg _ a,spin_add]
  have b : conj (spin (p.heading t-p.heading 0))*spin (p.heading t-p.heading 0)=1 := by
    rw [mul_comm,Complex.mul_conj',spin_unit];simp
  unfold rigid
  change p.D*p.slow.Y t*(conj _ * conj _)*(spin (p.heading t-p.heading 0)*spin (-a))=_
  linear_combination p.D*p.slow.Y t*conj (p.slow.e 0)*spin (-a)*b
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.frame_read
