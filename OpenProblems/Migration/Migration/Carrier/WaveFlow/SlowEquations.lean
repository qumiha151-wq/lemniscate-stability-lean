import Migration.Carrier.WaveFlow.SlowSolver

/-! # Height, density and flux identities of the first variation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
variable {y : Input} {u : Correction}

/-- Evaluate in the original time coordinate r ≤ 0. -/
def val (v : Waves) (r x : ℝ) := view (-r) x v

def height (u : Correction) := Law.heat.run u.1
def flux (y : Input) (u : Correction) := dw y u + u.2.1

theorem height_x (u : Correction) (r x : ℝ) :
    HasDerivAt (val (height u) r) (val (fx u) r x) x := by
  unfold val fx
  rw [Law.lift_view]
  exact jet_deriv 0 _ _ _

theorem height_xx (u : Correction) (r x : ℝ) :
    HasDerivAt (val (fx u) r) (val (fxx u) r x) x := by
  unfold val
  simp only [fx,fxx,Law.lift_view]
  exact jet_deriv 1 (-r) x (Law.heat.run u.1)

theorem height_r (u : Correction) (hr : r<0) (x : ℝ) :
    HasDerivAt (fun s => val (height u) s x)
      (-(val (fxx u) r x + val u.1 r x)) r := by
  apply ((Law.heat.equation 0 u.1 x (neg_pos.mpr hr)).comp r (hasDerivAt_id' r).neg).congr_deriv
  simp only [val,fxx,Law.lift_view,Law.sign,Law.order,zero_add,view]
  ring

theorem dv_x (y : Input) (u : Correction) (r x : ℝ) :
    HasDerivAt (val (dv y u) r) (val (dw y u) r x) x := by
  unfold val
  simp only [dv,dw,map_sub,gradient_value,Law.lift_view]
  exact (jet_deriv 0 _ _ _).sub (jet_deriv 0 _ _ _)

theorem flux_x (y : Input) (u : Correction) (r x : ℝ) :
    HasDerivAt (val (flux y u) r)
      (jet 2 (-r) x (density u.2.1) - jet 2 (-r) x (Law.reverse.run (y 8)) +
        jet 1 (-r) x u.2.1) x := by
  unfold val
  simp only [flux,dw,map_add,map_sub,gradient_value,Law.lift_view]
  exact ((jet_deriv 1 _ _ _).sub (jet_deriv 1 _ _ _)).add (jet_deriv 0 _ _ _)

theorem dv_r (y : Input) (u : Correction) (hr : r<0) (x : ℝ) :
    HasDerivAt (fun s => val (dv y u) s x)
      (deriv (val (flux y u) r) x + val (y 8) r x) r := by
  have h := neg_pos.mpr hr
  have e := (density_time u.2.1 0 x h).sub (Law.reverse.equation 0 (y 8) x h)
  rw [(flux_x ..).deriv]
  simp only [val,dv,map_sub,view]
  apply (e.comp r (hasDerivAt_id' r).neg).congr_deriv
  simp only [Law.sign,Law.order,zero_add]
  ring

theorem trace (u : Correction) (x : ℝ) :
    val (height u) 0 x = val (height u) 0 0 := by
  rw [val,val,neg_zero,height,Law.initial (by decide : Law.heat ≠ .reverse)]

theorem decay (v : Waves) (j : ℕ) (x : ℝ) (hr : r≤0) :
    |iteratedDeriv j (val v r) x| ≤ Real.exp (r/2) * j.factorial * ‖v‖ := by
  unfold val
  rw [view_jet,← show fall (-r) = Real.exp (r/2) by rw [fall_eq (neg_nonneg.mpr hr),neg_neg]]
  exact jet_bound ..

end Slow

end

/-! ## The three equations of the first variation in physical variables -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
variable {y : Input} {u : Correction}

def Solves (y : Input) (u : Correction) := u = changeData y u

namespace Solves

theorem ratio (h : Solves y u) (r x : ℝ) :
    val (dd y u) r x * (1+(val (y 0) r x)^2) +
      (1+val (y 2) r x) * (2 * val (y 0) r x * val (dp y u) r x) =
    val (dv y u) r x := by
  have e : u.2.2 = ratioChange y u := congrArg (fun v : Correction => v.2.2) h
  have b := congrArg (view (-r) x) e
  simp only [ratioChange,dd,map_sub,map_add,map_neg,Graph.sc_view,view_plusOne,view_times] at b
  simp only [val,dd,map_add]
  linear_combination b

theorem vertical (h : Solves y u) (hr : r<0) (x : ℝ) :
    deriv (fun s => val (height u) s x) r +
      (1+val (y 2) r x)^2 * (val (fxx u) r x + 2 * val (y 5) r x) +
      2 * (1+val (y 2) r x) * val (dd y u) r x * val (y 1) r x -
      val (y 6) r x = 0 := by
  have e : u.1 = heightChange y u := congrArg Prod.fst h
  have b := congrArg (view (-r) x) e
  simp only [heightChange,map_sub,map_add,Graph.sc_view,view_plusOne,view_times] at b
  rw [(height_r u hr x).deriv]
  unfold val
  linear_combination -b

theorem current (h : Solves y u) (r x : ℝ) :
    let D := 1+val (y 2) r x
    let d := val (dd y u) r x
    let p := val (y 0) r x
    let q := val (y 1) r x
    val (flux y u) r x =
      D^2 * val (dw y u) r x + 2*D*d*val (y 3) r x - 6*D^2*d*p*q -
        2*D^3*(val (dp y u) r x*q + p*val (dq y u) r x) + val (y 7) r x := by
  have e : u.2.1 = fluxChange y u := congrArg (fun v : Correction => v.2.1) h
  have b := congrArg (view (-r) x) e
  simp only [fluxChange,map_sub,map_add,Graph.sc_view,view_plusOne,view_times] at b
  simp only [val,flux,map_add]
  linear_combination b

end Solves

theorem local_solution :
    ∃ (U : Input → Correction) (δ C : ℝ), 0<δ ∧ 0<C ∧ U 0 = 0 ∧
      ∀ y : Input, ‖y‖≤δ → ContDiffAt ℝ ω U y ∧ Solves y (U y) ∧ ‖U y‖ ≤ C*‖y‖ := by
  obtain ⟨U,C,h,e,d⟩ := solve_change
  obtain ⟨s,i,r⟩ := Metric.eventually_nhds_iff.mp d
  exact ⟨U,s/2,C,by positivity,h,e,
    fun y hy => r (by rw [dist_zero_right]; linarith)⟩

end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.height_r
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.dv_r
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.trace
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.decay
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.local_solution
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Solves.ratio
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Solves.vertical
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Solves.current
