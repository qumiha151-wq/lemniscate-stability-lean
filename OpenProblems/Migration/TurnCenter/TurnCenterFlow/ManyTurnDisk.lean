import TurnCenterFlow.CenterDrift

/-! # Common convex hull disks at arbitrary multiple turning -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace MigrationGeometry.Flow.TurnCenter
namespace Actual

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

/-- The excess used in the signed-width criterion. -/
def deficit (c : ForwardImmersion) (n t : ℝ) :=
  2*c.normalizedProduct t-(2*π*n)^2
def deviation (c : ForwardImmersion) (n t : ℝ) := √(deficit c n t)/(2*π*|n|)

namespace Run
variable (r : Run)
theorem diff_eq (h : 0≤t) :
    deficit r.c r.n t = 4*π^2*(r.n^2*(r.cut h).t^2) := by
  have i := (r.cut h).excess
  rw [r.energy,mul_assoc 2] at i
  exact i

theorem dev_eq (h : 0≤t) : deviation r.c r.n t = (r.cut h).t := by
  rw [deviation,r.diff_eq h,
    show 4*π^2*(r.n^2*(r.cut h).t^2)=(2*π*|r.n| *(r.cut h).t)^2 by
      rw [mul_pow,mul_pow,sq_abs];ring,Real.sqrt_sq (by have := (r.cut h).t0;positivity)]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by positivity) (abs_ne_zero.mpr r.nz))

theorem control (hn : 1≤r.n^2) (start : deficit r.c r.n 0 ≤ NashConstants.allowance r.n)
    (h : 0≤t) : (r.cut h).t ≤ deviation r.c r.n 0 := by
  have i := r.c.deficit_product_antitone r.hf (r.c.physical_deficit_gap r.hf hn r.turn
    (by unfold deficit at start;linarith only [start]))
  rw [←r.dev_eq h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  unfold deficit
  linarith only [i (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h]

theorem projected_bound (hn : 1≤r.n^2)
    (start : deficit r.c r.n 0 ≤ NashConstants.allowance r.n)
    (b : WidthCap (deviation r.c r.n 0) (|r.n| *(deviation r.c r.n 0)^2)) :
    ∀ t (h : 0≤t), (r.cut h).SpeedBound (23/20*deviation r.c r.n 0) := by
  intro t h e he
  have i := r.control hn start h
  have y := (r.cut h).t0
  have u := width_cap_mono b y (show 0≤|r.n| *(r.cut h).t^2 by positivity)
    i (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y i 2) (abs_nonneg r.n))
  exact ((r.cut h).many_speed u.1 u.2.1 e he).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i (by norm_num)) (r.cut h).B0)
end Run

end Motion

end

/-! ## A common disk on the full multiple-turn range -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

namespace Motion

/-- Signed-width criterion, using the actual initial deficit. -/
theorem disk_of_width (hf : c.IsNormalFEF) (hn : 1≤n^2)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n)
    (start : deficit c n 0 ≤ NashConstants.allowance n)
    (b : WidthCap (deviation c n 0) (|n| *(deviation c n 0)^2))
    (hs : 0≤s) (st : s≤t) :
    Metric.closedBall (center c n s) (23/20*deviation c n 0*radius c n s+radius c n t/100)
      ⊆ convexHull ℝ (range (c.position t)) := by
  have nz : n≠0 := by intro z;rw [z] at hn;norm_num at hn
  let w : Run := ⟨c,hf,n,nz,turn⟩
  have ht := hs.trans st
  have pos := (w.cut ht).radius_pos
  rw [w.rad] at pos
  exact width_disk pos (w.drift (w.projected_bound hn start b) hs st)
    (w.support ht ((w.cut ht).many_support (w.control hn start ht) b))

/-- Both explicit thresholds in the width theorem, with either orientation. -/
theorem many_turn_disk (hf : c.IsNormalFEF)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n)
    (init : 2≤|n| ∧ deficit c n 0 ≤ 4*|n| ∨
      81≤|n| ∧ deficit c n 0 ≤ 8*π+12*√(1+16*n^2))
    (hs : 0≤s) (st : s≤t) :
    Metric.closedBall (center c n s) (23/20*deviation c n 0*radius c n s+radius c n t/100)
      ⊆ convexHull ℝ (range (c.position t)) := by
  have b : 2≤|n| := init.elim And.left fun u => by linarith only [u.1]
  have h : 0 < |n| := by linarith only [b]
  have hn : 1≤n^2 := by
    rw [←sq_abs];nlinarith only [b]
  let w : Run := ⟨c,hf,n,abs_pos.mp h,turn⟩
  have z : deviation c n 0=(w.cut le_rfl).t := w.dev_eq le_rfl
  have p := (w.cut (show (0:ℝ)≤0 from le_rfl)).t0
  have a : deficit c n 0=4*π^2*(n^2*(deviation c n 0)^2) := by
    rw [z];exact w.diff_eq le_rfl
  have d : 0≤deviation c n 0 := by rwa [z]
  apply disk_of_width hf hn turn _ _ hs st
  · rcases init with u|u
    · apply u.2.trans
      have r : |n| ≤ √(1+16*n^2) := by
        rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
        nlinarith only [sq_nonneg n]
      unfold NashConstants.allowance
      linarith only [r,pi_pos,h]
    · exact u.2
  · rcases init with u|u
    · apply width_cap_tiny b d
      apply le_of_mul_le_mul_left (a:=|n|) _ h
      have e := u.2
      rw [a,←sq_abs n] at e
      linarith only [e]
    · apply width_cap_high u.1 d
      rw [sq_abs,←a]
      exact u.2

end Motion

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.Run.control
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.disk_of_width
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Motion.many_turn_disk
