import Migration.WaveKernel

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
def T := 2 * Real.pi
theorem pos : 0 < T := mul_pos (by norm_num) Real.pi_pos

def int (u : ℝ → ℝ) (x : ℝ) := ∫ z in (0:ℝ)..x, u z
def adjust (u : ℝ → ℝ) (x : ℝ) := int u x - int (int u) T / T
def anchored (c : ℝ) (u : ℝ → ℝ) (x : ℝ) := c + int u x

variable {u v d : ℝ → ℝ}

@[simp] theorem start (u : ℝ → ℝ) : int u 0 = 0 := by simp [int]

theorem apply_int (h : Continuous u) (x : ℝ) : HasDerivAt (int u) (u x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem smooth_int (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (int u) := by
  have t := apply_int h.continuous
  exact contDiff_infty_iff_deriv.mpr ⟨fun z => (t z).differentiableAt,
    by rw [show deriv (int u) = u from funext fun z => (t z).deriv]; exact h⟩

theorem smooth_adjust (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (adjust u) :=
  (smooth_int h).sub contDiff_const

theorem smooth_anchored (c : ℝ) (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (anchored c u) :=
  contDiff_const.add (smooth_int h)

theorem integrate (h : Continuous d) (du : ∀ x, HasDerivAt u (d x) x) :
    ∀ x, u x = u 0 + int d x := by
  intro x
  have q (z : ℝ) : HasDerivAt (fun y => u y - int d y) 0 z := by
    have t := (du z).sub (apply_int h z)
    rw [sub_self] at t
    exact t
  have e := fixed q x
  rw [start] at e
  linarith

theorem periodic_rate (per : Function.Periodic u T) (du : ∀ x, HasDerivAt u (d x) x) :
    Function.Periodic d T := by
  intro x
  have a := (du (x+T)).comp x ((hasDerivAt_id' x).add_const T)
  rw [mul_one] at a
  have b : HasDerivAt u (d (x+T)) x := by
    convert a using 1 <;> try rfl
    exact funext fun z => (per z).symm
  exact b.unique (du x)

theorem test (h : Continuous d) (du : ∀ x, HasDerivAt u (d x) x)
    (per : Function.Periodic u T) : int d T = 0 := by
  have v := integrate h du T
  rw [show T = (0:ℝ)+T by rw [zero_add],per 0,zero_add] at v
  linarith

theorem close (h : Continuous d) (per : Function.Periodic d T) (zero : int d T = 0)
    (c : ℝ) : Function.Periodic (anchored c d) T := by
  have a := apply_int h
  have w (x : ℝ) : HasDerivAt (fun z => int d (z+T) - int d z) 0 x := by
    have v := ((a (x+T)).comp x ((hasDerivAt_id' x).add_const T)).sub (a x)
    convert v using 1 <;> try rfl
    simp only [per x,mul_one,sub_self]
  intro x
  unfold anchored
  have eq := fixed w x
  rw [zero_add,start,zero] at eq
  linarith

theorem center (h : Continuous d) (du : ∀ x, HasDerivAt u (d x) x)
    (dv : ∀ x, HasDerivAt v (u x) x) (per : Function.Periodic v T) :
    u = adjust d := by
  have hv := test (continuous_iff_continuousAt.mpr (fun x => (du x).continuousAt)) dv per
  have di := integrate h du
  have d0 (x : ℝ) : HasDerivAt (fun z => int u z - u 0 * z) (int d x) x := by
    have w := (apply_int (continuous_iff_continuousAt.mpr (fun y => (du y).continuousAt)) x).sub
      ((hasDerivAt_id' x).const_mul (u 0))
    rw [di x,mul_one,add_sub_cancel_left] at w
    exact w
  have q := integrate (continuous_iff_continuousAt.mpr
    (fun x => (apply_int h x).continuousAt)) d0 T
  rw [hv,start,mul_zero] at q
  ext x
  rw [di x,adjust]
  have e : int (int d) T / T = -u 0 := (div_eq_iff pos.ne').mpr (by linarith)
  rw [e]
  ring

theorem balanced (h : Continuous u) : int (adjust u) T = 0 := by
  have c := continuous_iff_continuousAt.mpr (fun x => (apply_int h x).continuousAt)
  have k : Continuous (adjust u) := c.sub continuous_const
  have w (x : ℝ) : HasDerivAt (fun z => int (int u) z - int (int u) T / T * z) (adjust u x) x := by
    have q := (apply_int c x).sub ((hasDerivAt_id' x).const_mul (int (int u) T / T))
    rw [mul_one] at q
    exact q
  have e := integrate k w T
  rw [start,mul_zero,div_mul_cancel₀ _ pos.ne'] at e
  linarith

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.center
#print axioms MigrationGeometry.Wave.Plane.Inverse.balanced
