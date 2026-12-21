import Migration.Carrier.SecantAverage

/-! # Join the two shorter oriented chords at the half-period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {X : ℝ → ℂ} {x y h : ℝ}

/-- The denominator is the shorter parameter distance. The sign records
the direction from the first endpoint to the second. -/
def secant (X : ℝ → ℂ) (x h : ℝ) :=
  if h ≤ π then meanT X x h else -meanT X (x+h) (2*π-h)

variable (p : Embedded X)
include p

theorem half_match (x : ℝ) :
    meanT X x π = -meanT X (x+π) π := by
  apply (smul_right_injective ℂ Real.pi_pos.ne')
  dsimp only
  rw [smul_neg,meanT_diff p.reg,meanT_diff p.reg,show x+π+π=x+2*π by ring,p.per,neg_sub]

theorem second (x : ℝ) (u : π ≤ h) :
    secant X x h = -meanT X (x+h) (2*π-h) := by
  rcases u.eq_or_lt with rfl|v
  · rw [secant,if_pos le_rfl,show 2*π-π=π by ring,half_match p]
  rw [secant,if_neg v.not_ge]

theorem secant_cont : Continuous (Function.uncurry (secant X)) := by
  have e := meanT_cont p.reg
  apply continuous_if_le continuous_snd (continuous_const (y:=π)) e.continuousOn
    ((e.comp ((continuous_fst.add continuous_snd).prodMk
      ((continuous_const (y:=2*π)).sub continuous_snd))).neg.continuousOn)
  rintro ⟨x,y⟩ h
  change y = π at h
  subst y
  change meanT X x π = -meanT X (x+π) (2*π-π)
  rw [show 2*π-π=π by ring,half_match p]

theorem flip (x h : ℝ) :
    secant X (x+h) (2*π-h) = -secant X x h := by
  rcases le_total h π with u|u
  · rw [second p _ (show π ≤ 2*π-h by linarith),show x+h+(2*π-h) = x+2*π by ring,
      sub_sub_cancel,meanT_periodic p.per,secant,if_pos u]
  rw [second p x u,neg_neg,secant,if_pos (show 2*π-h ≤ π by linarith)]

omit p in
theorem secant_zero (X : ℝ → ℂ) (x : ℝ) : secant X x 0 = deriv X x := by
  rw [secant,if_pos Real.pi_pos.le,meanT_zero]

theorem secant_end (x : ℝ) : secant X x (2*π) = -deriv X x := by
  simpa only [sub_zero,add_zero,secant_zero] using flip p x 0

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.secant_cont
#print axioms MigrationGeometry.Carrier.Degree.flip
#print axioms MigrationGeometry.Carrier.Degree.secant_end
