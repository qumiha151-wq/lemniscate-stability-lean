import SolitonClassification.Mirror.GeneratorRecovery

/-! # Recovering both components of the moving position from a similarity of curvatures -/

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

namespace Change
open ShapeMoments.Shooting
variable {p q : Profile} {δ s r : ℝ} (h : Change p q δ s r)
include h

theorem frame (t : ℝ) :
    r*q.c.tangentSupport t=p.c.tangentSupport (s+r*t) ∧
    r*q.c.normalSupport t=δ*p.c.normalSupport (s+r*t) := by
  have y := h.along t
  have e := h.force t
  rw [companion,companion,h.dilation,h.rotation] at y
  rw [load_eq,load_eq,h.dilation,h.rotation] at e
  have k : r^3*(p.a^2+p.b^2)≠0 :=
    mul_ne_zero (pow_ne_zero _ h.rate) (add_pos_of_pos_of_nonneg (sq_pos_of_pos p.ap)
      (sq_nonneg _)).ne'
  constructor
  · apply mul_left_cancel₀ k
    rcases h.sign with rfl|rfl
    · linear_combination p.a*y-p.b*e
    linear_combination p.a*y+p.b*e
  apply mul_left_cancel₀ k
  rcases h.sign with rfl|rfl
  · linear_combination -p.b*y-p.a*e
  linear_combination p.b*y-p.a*e

theorem generator : q.D=((r^4:ℝ):ℂ)*(if δ=1 then p.D else conj p.D) := by
  rw [Profile.D,Profile.D,h.dilation,h.rotation]
  rcases h.sign with rfl|rfl
  · rw [if_pos rfl];push_cast;ring
  rw [if_neg (by norm_num : (-1:ℝ)≠1)]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem same_scale (y : p.a=q.a) : |r|=1 := by
  have i := mul_right_cancel₀ p.ap.ne'
    (show r^4*p.a=1*p.a by rw [←h.dilation,y,one_mul])
  apply (pow_left_inj₀ (abs_nonneg r) zero_le_one (by decide : (4:ℕ)≠0)).mp
  rw [←abs_pow,i,one_pow,abs_one]

end Change

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.frame
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.generator
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.same_scale
