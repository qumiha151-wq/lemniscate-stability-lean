import LengthGrowth.ActualFlow.PureTime
import LengthGrowth.ActualFlow.OdeSpatial
import LengthGrowth.ActualFlow.LoopFields

/-! Joint continuity of every spatial derivative after the change
to physical time and material labels. The constant extension at time
zero is used only for spatial regularity. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def future (f : ℝ → ℝ → ℝ) (t z : ℝ) := f (max t 0) z

theorem future_eq (f : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : future f t = f t :=
  congrArg f (max_eq_left ht)

theorem AllSpace.of_step {f g : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hd : ∀ t z, HasDerivAt (f t) (g t z) z) (hg : AllSpace g) : AllSpace f := by
  intro n
  cases n with
  | zero => exact hf
  | succ n => exact OdeSpace.of_step hf hd (hg n)

theorem future_clock : Continuous (fun t : ℝ => loopClock (max t 0)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (loopClock_deriv (le_max_right t 0)).continuousAt.comp
    (f := fun r : ℝ => max r 0) (continuous_id.max continuous_const).continuousAt

theorem future_scale : Continuous (fun t : ℝ => loopScale (max t 0)) :=
  (future_clock.div_const 2).rexp

private theorem future_pos (t : ℝ) : 0 < loopClock (max t 0) :=
  loopClock_pos (le_max_right _ _)

namespace UnitFlow

variable {R ω : ℝ} {l : ℝ → ℝ} {W : LoopData} {Q Z : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem futureZ (hz : OdeTrace (labelRate l W) Z) : AllSpace (future (pureZ Z)) := by
  have hu : AllSpace Z := hz.space h.label_space
  exact hu.retime (future_clock.sub continuous_const)

private theorem clockK : AllSpace (fun t => loopK W (loopClock (max t 0))) :=
  AllSpace.of_jet (fun t => h.loopK_smooth (future_pos t))
    (fun n => (h.loopK_joint n).retime future_clock future_pos)

private theorem clockLength : AllSpace (fun t _ => l (loopClock (max t 0))) :=
  AllSpace.scalar _ (h.length.comp future_clock)

private theorem clockTheta : AllSpace (future (physTheta l W)) :=
  AllSpace.of_step (h.loopTheta_local.retime future_clock future_pos)
    (fun t => h.loopTheta_z (future_pos t)) (h.clockLength.mul h.clockK)

theorem futureTheta (hz : OdeTrace (labelRate l W) Z) :
    AllSpace (future (relabel (physTheta l W) (pureZ Z))) :=
  h.clockTheta.comp (h.futureZ hz)

theorem futureK (hz : OdeTrace (labelRate l W) Z) :
    AllSpace (future (relabel (physK W) (pureZ Z))) :=
  (AllSpace.scalar _ (future_scale.inv₀ (fun t => (loopScale_pos (max t 0)).ne'))).mul
    (h.clockK.comp (h.futureZ hz))

theorem futureX (hz : OdeTrace (labelRate l W) Z) :
    AllSpace (future (relabel (physX l W) (pureZ Z))) := by
  have hx : AllSpace (fun t => loopX l W (loopClock (max t 0))) :=
    AllSpace.of_step (h.loopX_local.retime future_clock future_pos)
      (fun t => h.loopX_z (future_pos t)) (h.clockLength.mul h.clockTheta.cos)
  exact (AllSpace.scalar _ future_scale).mul (hx.comp (h.futureZ hz))

theorem futureY (hz : OdeTrace (labelRate l W) Z) :
    AllSpace (future (relabel (physY l W) (pureZ Z))) := by
  have hy : AllSpace (fun t => loopY l W (loopClock (max t 0))) :=
    AllSpace.of_step (h.loopY_local.retime future_clock future_pos)
      (fun t => h.loopY_z (future_pos t)) (h.clockLength.mul h.clockTheta.sin)
  exact (AllSpace.scalar _ future_scale).mul (hy.comp (h.futureZ hz))

theorem futureSpeed (hz : OdeTrace (labelRate l W) Z) :
    AllSpace (future (relSpeed (physSpeed l) (pureZ Z))) :=
  ((AllSpace.scalar _ future_scale).mul h.clockLength).mul (h.futureZ hz).deriv

#print axioms futureZ
#print axioms futureTheta
#print axioms futureK
#print axioms futureX
#print axioms futureY
#print axioms futureSpeed

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join
