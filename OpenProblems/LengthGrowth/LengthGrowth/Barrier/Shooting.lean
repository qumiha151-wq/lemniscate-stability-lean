import LengthGrowth.Barrier.Arclength
import LengthGrowth.Barrier.Terminal
import LengthGrowth.ActualFlow.ShortExistence
import LengthGrowth.ActualFlow.RealPlaneSharp
import LengthGrowth.ActualFlow.RotatingCertificate

/-! Exact orbits and the two-parameter terminal map. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open LengthGrowth.RotatingFront
open Tail Matching Short
open Real Terminal

/-- Only these six exact identities connect the interior estimate
to the outer stable plane and the reflection point. -/
structure Fits (y v w : Lines) : Prop where
  base : sample y 0 = origin seedP seedW
  left : sample v 0 = origin (-33079 / 2^40) (-1473659 / 2^40)
  right : sample w 0 = origin (-1691909 / 2^40) (-181365 / 2^40)
  center : sample y π = Y48
  a : sample v π = W48Left
  b : sample w π = W48Right

variable {y v w : Lines} {r : List ℤ}

theorem Fits.initial (h : Fits y v w) (p : Param) :
    trial y v w p 0 = origin (seedP+slopeShift p) (seedW+spinShift p) :=
  init_trial y v w h.base h.left h.right p

theorem Fits.terminal (h : Fits y v w) (p : Param) :
    trial y v w p π = Y48 + W48 p := by
  rw [trial,h.center,h.a,h.b,W48_apply,add_assoc]

theorem Fits.spin (h : Fits y v w) (p : Param) :
    frequency y v w p = seedW + W48 p 4 := by
  rw [←trial_constant y v w p π,h.terminal,Pi.add_apply,last_omega]

def flight (y v w : Lines) (p : Param) : ℝ → FiveVec :=
  Classical.choose (Short.exists_global_path (trial y v w p 0))

theorem flight_start (y v w : Lines) (p : Param) :
    flight y v w p 0 = trial y v w p 0 :=
  (Classical.choose_spec (Short.exists_global_path (trial y v w p 0))).1

theorem flight_deriv (y v w : Lines) (p : Param) (s : ℝ) :
    HasDerivAt (flight y v w p) (motion (flight y v w p s)) s :=
  ((Classical.choose_spec (Short.exists_global_path (trial y v w p 0))).2 s).1

theorem flight_spin (y v w : Lines) (p : Param) (s : ℝ) :
    flight y v w p s 4 = frequency y v w p :=
  ((Classical.choose_spec (Short.exists_global_path (trial y v w p 0))).2 s).2

theorem flight_true (y v w : Lines) (p : Param) :
    Orbit y v w p (fromArc (flight y v w p)) :=
  orbit_of_arc (flight_start y v w p) (flight_deriv y v w p) (flight_spin y v w p)

def terminalError (y v w : Lines) (p : Param) :=
  deviation y v w p (fromArc (flight y v w p)) π

def Sound.endpoint (h : Sound y v w r) : Endpoint where
  x₀ := readout Y48
  W := W48
  e := terminalError y v w
  nominal := last_nominal
  residual := last_residual
  response := last_response
  columns := last_columns
  freq := last_freq
  size _ hp := (h.at_stop (flight_true y v w) hp hp).1
  lip _ _ hp hq := (h.at_stop (flight_true y v w) hp hq).2

end

section

open LengthGrowth.RotatingFront
open Tail Matching Short
open Real Terminal

theorem junction (x Y b : State) (h : x 4 = Y 4 + b 4) :
    readout x = readout Y + extract b + (project x - project (Y+b)) := by
  apply eq_four
  · change x 0-1 = Y 0-1 + b 0 + (x 0-(Y 0+b 0))
    ring
  · change x 1 = Y 1 + b 1 + (x 1-(Y 1+b 1))
    ring
  · change x 2-1/2 = Y 2-1/2 + b 2 + (x 2-(Y 2+b 2))
    ring
  · change x 3+x 4 = Y 3+Y 4 + (b 3+b 4) + (x 3-(Y 3+b 3))
    rw [h]
    ring

variable {y v w : Lines} {r : List ℤ}

theorem Fits.offset (h : Fits y v w) (p : Param) :
    readout (flight y v w p 48) = readout Y48 + extract (W48 p) + terminalError y v w p := by
  unfold terminalError deviation fromArc
  rw [clock_stop,←project_trial,h.terminal]
  apply junction
  rw [flight_spin,h.spin,last_omega]

def Sound.arc (h : Sound y v w r) (e : Fits y v w) : FiniteArc h.endpoint where
  y := flight y v w
  deriv p _ s _ := flight_deriv y v w p s
  symmetry p _ := by
    rw [flight_start,e.initial]
    funext i
    fin_cases i <;> simp [Matching.flip,origin]
  offset p _ := e.offset p
  frequency p _ := (flight_spin y v w p 48).trans (e.spin p)

/-- The exact global profile and exponential decay at the physical
endpoint 48. This result is independent of how the trial was found. -/
theorem Sound.realizes (h : Sound y v w r) (e : Fits y v w) :
    Realized (h.arc e) := RealPlanes.short_profile (h.arc e)

end

end LengthGrowth.Barrier
