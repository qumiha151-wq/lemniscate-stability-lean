import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two cubic corrections for the normal quadratic form. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

/-! Two cubic multipliers for the normal operator of a Bernoulli lemniscate.
The second one is used on the subspace cut out by a single trace. -/

inductive Test where
  | all
  | pinned

namespace Test

def bound : Test → ℝ
  | all => 3
  | pinned => -(7/2)

def a : Test → ℝ → ℝ
  | all, z => z * (87 + 28*z + 14*z^2) / 2
  | pinned, z => z * (124 - 122*z + 95*z^2) / 2

def b : Test → ℝ → ℝ
  | all, z => (39 - z - 6*z^2 - 27*z^3) / 2
  | pinned, z => (41 - 26*z + 4*z^2 - 7*z^3) / 2

def c : Test → ℝ → ℝ
  | all, z => z * (14 - 6*z + 7*z^2) / 2
  | pinned, z => (-7 + 32*z - 38*z^2 + 41*z^3) / 2

def da : Test → ℝ → ℝ
  | all, z => (87 + 56*z + 42*z^2) / 2
  | pinned, z => (124 - 244*z + 285*z^2) / 2

def db : Test → ℝ → ℝ
  | all, z => (-1 - 12*z - 81*z^2) / 2
  | pinned, z => (-26 + 8*z - 21*z^2) / 2

def dc : Test → ℝ → ℝ
  | all, z => (14 - 12*z + 21*z^2) / 2
  | pinned, z => (32 - 76*z + 123*z^2) / 2

def u (z : ℝ) := 1-z^2
def speedSq (z : ℝ) := u z * (1 + u z) / 2
def accel (z : ℝ) := -z * (1+2*u z) / 2
def potential (z : ℝ) := 153/4 + 45/4 * (u z)^2

variable (t : Test)

def first (z : ℝ) := 4 * (potential z + t.bound +
    speedSq z * t.da z + accel z * t.a z) - t.b z ^ 2

def last (z : ℝ) := 4 * (-45*u z + 2*t.b z +
    speedSq z * t.dc z + accel z * t.c z) - speedSq z * t.c z ^ 2

def mixed (z : ℝ) := 4 * (t.a z + t.db z) - t.b z * t.c z

def det (z : ℝ) := t.first z * t.last z - speedSq z * t.mixed z ^ 2

theorem a_zero : t.a 0 = 0 := by cases t <;> simp [a]

end Test

end

section

namespace Test

set_option maxHeartbeats 4600000

theorem all_exp_first_start (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < first all x := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (first all x - 1/2) =
      13 * (1-2*x)^6 +
      682 * x^1 * (1-2*x)^5 +
      4395 * x^2 * (1-2*x)^4 +
      11046 * x^3 * (1-2*x)^3 +
      12698 * x^4 * (1-2*x)^2 +
      6940 * x^5 * (1-2*x)^1 +
      1679 * x^6 := by
    unfold first
    simp only [potential, accel, speedSq, u, a, b, da, bound]
    ring
  have hn : 0 ≤ 4 * (first all x - 1/2) := by
    rw [e]
    positivity
  linarith

theorem all_exp_first_end (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < first all (1-x) := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (first all (1-x) - 1/2) =
      117 * (1-2*x)^6 +
      1136 * x^1 * (1-2*x)^5 +
      3230 * x^2 * (1-2*x)^4 +
      3926 * x^3 * (1-2*x)^3 +
      3183 * x^4 * (1-2*x)^2 +
      3134 * x^5 * (1-2*x)^1 +
      1679 * x^6 := by
    unfold first
    simp only [potential, accel, speedSq, u, a, b, da, bound]
    ring
  have hn : 0 ≤ 4 * (first all (1-x) - 1/2) := by
    rw [e]
    positivity
  linarith

theorem pinned_exp_first_start (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < first pinned x := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (first pinned x - 1/2) =
      45 * (1-2*x)^6 +
      720 * x^1 * (1-2*x)^5 +
      2440 * x^2 * (1-2*x)^4 +
      3094 * x^3 * (1-2*x)^3 +
      3532 * x^4 * (1-2*x)^2 +
      4224 * x^5 * (1-2*x)^1 +
      2043 * x^6 := by
    unfold first
    simp only [potential, accel, speedSq, u, a, b, da, bound]
    ring
  have hn : 0 ≤ 4 * (first pinned x - 1/2) := by
    rw [e]
    positivity
  linarith

theorem pinned_exp_first_end (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < first pinned (1-x) := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (first pinned (1-x) - 1/2) =
      22 * (1-2*x)^6 +
      144 * x^1 * (1-2*x)^5 +
      2755 * x^2 * (1-2*x)^4 +
      9654 * x^3 * (1-2*x)^3 +
      13057 * x^4 * (1-2*x)^2 +
      8034 * x^5 * (1-2*x)^1 +
      2043 * x^6 := by
    unfold first
    simp only [potential, accel, speedSq, u, a, b, da, bound]
    ring
  have hn : 0 ≤ 4 * (first pinned (1-x) - 1/2) := by
    rw [e]
    positivity
  linarith

end Test

end

section

namespace Test

set_option maxHeartbeats 4600000

theorem all_exp_det_start (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < det all x := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (det all x - 1/2) =
      42 * (1-2*x)^16 +
      3244 * x^1 * (1-2*x)^15 +
      55418 * x^2 * (1-2*x)^14 +
      465894 * x^3 * (1-2*x)^13 +
      2382052 * x^4 * (1-2*x)^12 +
      8248400 * x^5 * (1-2*x)^11 +
      21264091 * x^6 * (1-2*x)^10 +
      46066496 * x^7 * (1-2*x)^9 +
      93487787 * x^8 * (1-2*x)^8 +
      175561390 * x^9 * (1-2*x)^7 +
      273584976 * x^10 * (1-2*x)^6 +
      322085048 * x^11 * (1-2*x)^5 +
      271412732 * x^12 * (1-2*x)^4 +
      157992322 * x^13 * (1-2*x)^3 +
      61294136 * x^14 * (1-2*x)^2 +
      14881036 * x^15 * (1-2*x)^1 +
      1823189 * x^16 := by
    unfold det first last mixed
    simp only [potential, accel, speedSq, u, a, b, c, da, db, dc, bound]
    ring
  have hn : 0 ≤ 4 * (det all x - 1/2) := by
    rw [e]
    positivity
  linarith

theorem all_exp_det_end (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < det all (1-x) := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (det all (1-x) - 1/2) =
      593 * (1-2*x)^16 +
      5196 * x^1 * (1-2*x)^15 +
      4745 * x^2 * (1-2*x)^14 +
      33198 * x^3 * (1-2*x)^13 +
      1775213 * x^4 * (1-2*x)^12 +
      16206484 * x^5 * (1-2*x)^11 +
      76195235 * x^6 * (1-2*x)^10 +
      227106484 * x^7 * (1-2*x)^9 +
      465176381 * x^8 * (1-2*x)^8 +
      680458792 * x^9 * (1-2*x)^7 +
      725862208 * x^10 * (1-2*x)^6 +
      573607536 * x^11 * (1-2*x)^5 +
      342611522 * x^12 * (1-2*x)^4 +
      158602642 * x^13 * (1-2*x)^3 +
      56861276 * x^14 * (1-2*x)^2 +
      14289988 * x^15 * (1-2*x)^1 +
      1823189 * x^16 := by
    unfold det first last mixed
    simp only [potential, accel, speedSq, u, a, b, c, da, db, dc, bound]
    ring
  have hn : 0 ≤ 4 * (det all (1-x) - 1/2) := by
    rw [e]
    positivity
  linarith

end Test

end

section

namespace Test

set_option maxHeartbeats 4600000

theorem pinned_exp_det_start (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < det pinned x := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 8 * (det pinned x - 1/2) =
      236 * (1-2*x)^16 +
      43462 * x^1 * (1-2*x)^15 +
      795784 * x^2 * (1-2*x)^14 +
      6672420 * x^3 * (1-2*x)^13 +
      32830806 * x^4 * (1-2*x)^12 +
      104939106 * x^5 * (1-2*x)^11 +
      230474383 * x^6 * (1-2*x)^10 +
      364345056 * x^7 * (1-2*x)^9 +
      442628948 * x^8 * (1-2*x)^8 +
      456479090 * x^9 * (1-2*x)^7 +
      432126627 * x^10 * (1-2*x)^6 +
      364702210 * x^11 * (1-2*x)^5 +
      253000863 * x^12 * (1-2*x)^4 +
      139393276 * x^13 * (1-2*x)^3 +
      60309448 * x^14 * (1-2*x)^2 +
      18388828 * x^15 * (1-2*x)^1 +
      2797309 * x^16 := by
    unfold det first last mixed
    simp only [potential, accel, speedSq, u, a, b, c, da, db, dc, bound]
    ring
  have hn : 0 ≤ 8 * (det pinned x - 1/2) := by
    rw [e]
    positivity
  linarith

theorem pinned_exp_det_end (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < det pinned (1-x) := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 8 * (det pinned (1-x) - 1/2) =
      956 * (1-2*x)^16 +
      5744 * x^1 * (1-2*x)^15 +
      73176 * x^2 * (1-2*x)^14 +
      906858 * x^3 * (1-2*x)^13 +
      5041904 * x^4 * (1-2*x)^12 +
      15053156 * x^5 * (1-2*x)^11 +
      31571097 * x^6 * (1-2*x)^10 +
      75859424 * x^7 * (1-2*x)^9 +
      218962670 * x^8 * (1-2*x)^8 +
      504808866 * x^9 * (1-2*x)^7 +
      800939775 * x^10 * (1-2*x)^6 +
      869167182 * x^11 * (1-2*x)^5 +
      653233683 * x^12 * (1-2*x)^4 +
      340605096 * x^13 * (1-2*x)^3 +
      120154108 * x^14 * (1-2*x)^2 +
      26368116 * x^15 * (1-2*x)^1 +
      2797309 * x^16 := by
    unfold det first last mixed
    simp only [potential, accel, speedSq, u, a, b, c, da, db, dc, bound]
    ring
  have hn : 0 ≤ 8 * (det pinned (1-x) - 1/2) := by
    rw [e]
    positivity
  linarith

end Test

end

section

namespace Test

variable {z v : ℝ} (t : Test)

theorem positive (hz : z ∈ Icc (0:ℝ) 1) : 0 < t.first z ∧ 0 < t.det z := by
  obtain ⟨h,k⟩ := hz
  rcases le_total z (1/2) with m | m
  · cases t with
    | all => exact ⟨all_exp_first_start z h m,all_exp_det_start z h m⟩
    | pinned => exact ⟨pinned_exp_first_start z h m,pinned_exp_det_start z h m⟩
  have l : 0 ≤ 1-z := by linarith
  have r : 1-z ≤ 1/2 := by linarith
  rw [←sub_sub_cancel 1 z]
  cases t with
  | all => exact ⟨all_exp_first_end _ l r,all_exp_det_end _ l r⟩
  | pinned => exact ⟨pinned_exp_first_end _ l r,pinned_exp_det_end _ l r⟩

def quadratic (z v f y h : ℝ) : ℝ :=
  4*h^2 + 2*(t.b z*f + v*t.c z*y)*h +
  (potential z + t.bound + speedSq z*t.da z + accel z*t.a z)*f^2 +
  2*v*(t.a z + t.db z)*f*y +
  (-45*u z + 2*t.b z + speedSq z*t.dc z + accel z*t.c z)*y^2

/-- One completed square for the highest derivative and a two by two minor. -/
theorem squares (hv : v^2 = speedSq z) (f y h : ℝ) :
    4*t.first z*t.quadratic z v f y h =
      t.first z*(4*h + t.b z*f + v*t.c z*y)^2 +
      (t.first z*f + v*t.mixed z*y)^2 + t.det z*y^2 := by
  have h₁ : 4*t.quadratic z v f y h =
      (4*h + t.b z*f + v*t.c z*y)^2 + t.first z*f^2 +
      2*v*t.mixed z*f*y + t.last z*y^2 := by
    unfold quadratic first last mixed
    linear_combination -(t.c z)^2*y^2 * hv
  rw [show 4*t.first z*t.quadratic z v f y h =
      t.first z * (4*t.quadratic z v f y h) by ring, h₁, det]
  linear_combination -(t.mixed z)^2*y^2 * hv

theorem nonneg (hz : z ∈ Icc (0:ℝ) 1) (hv : v^2 = speedSq z) (f y h : ℝ) :
    0 ≤ t.quadratic z v f y h := by
  obtain ⟨ha,hb⟩ := t.positive hz
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*t.first z by positivity)
  rw [t.squares hv]
  positivity

end Test

end

section

namespace Test

variable {z : ℝ → ℝ} {x v : ℝ}

theorem a_deriv (t : Test) (hz : HasDerivAt z v x) :
    HasDerivAt (fun s => t.a (z s)) (t.da (z x) * v) x := by
  cases t with
  | all =>
    apply ((hz.mul ((((hz.const_mul 28).const_add 87)).add
      ((hz.pow 2).const_mul 14))).div_const 2).congr_deriv
    simp only [da, Pi.add_apply, Pi.pow_apply]
    ring
  | pinned =>
    apply ((hz.mul (((hz.const_mul 122).const_sub 124).add
      ((hz.pow 2).const_mul 95))).div_const 2).congr_deriv
    simp only [da, Pi.add_apply, Pi.pow_apply]
    ring

theorem b_deriv (t : Test) (hz : HasDerivAt z v x) :
    HasDerivAt (fun s => t.b (z s)) (t.db (z x) * v) x := by
  cases t with
  | all =>
    apply ((((hz.const_sub 39).sub ((hz.pow 2).const_mul 6)).sub
      ((hz.pow 3).const_mul 27)).div_const 2).congr_deriv
    simp only [db]
    ring
  | pinned =>
    apply (((((hz.const_mul 26).const_sub 41).add ((hz.pow 2).const_mul 4)).sub
      ((hz.pow 3).const_mul 7)).div_const 2).congr_deriv
    simp only [db]
    ring

theorem c_deriv (t : Test) (hz : HasDerivAt z v x) :
    HasDerivAt (fun s => t.c (z s)) (t.dc (z x) * v) x := by
  cases t with
  | all =>
    apply ((hz.mul (((hz.const_mul 6).const_sub 14).add
      ((hz.pow 2).const_mul 7))).div_const 2).congr_deriv
    simp only [dc, Pi.add_apply, Pi.pow_apply]
    ring
  | pinned =>
    apply (((((hz.const_mul 32).const_add (-7)).sub ((hz.pow 2).const_mul 38)).add
      ((hz.pow 3).const_mul 41)).div_const 2).congr_deriv
    simp only [dc]
    ring

def correction (t : Test) (z v f y : ℝ) : ℝ :=
  v*t.a z*f^2 + 2*t.b z*f*y + v*t.c z*y^2

def change (t : Test) (z v f y h : ℝ) : ℝ :=
  (accel z*t.a z + speedSq z*t.da z)*f^2 +
  2*v*(t.a z + t.db z)*f*y +
  (2*t.b z+accel z*t.c z + speedSq z*t.dc z)*y^2 +
  2*(t.b z*f+v*t.c z*y)*h

theorem correction_deriv (t : Test) {r f y : ℝ → ℝ} {h : ℝ}
    (hz : HasDerivAt z (r x) x) (hr : HasDerivAt r (accel (z x)) x)
    (hv : r x ^ 2 = speedSq (z x))
    (hf : HasDerivAt f (y x) x) (hy : HasDerivAt y h x) :
    HasDerivAt (fun s => t.correction (z s) (r s) (f s) (y s))
      (t.change (z x) (r x) (f x) (y x) h) x := by
  have ha := (hr.mul (t.a_deriv hz)).mul (hf.pow 2)
  have hb := (((t.b_deriv hz).const_mul 2).mul hf).mul hy
  have hc := (hr.mul (t.c_deriv hz)).mul (hy.pow 2)
  apply ((ha.add hb).add hc).congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply,change]
  linear_combination (t.da (z x)*f x^2 + t.dc (z x)*y x^2)*hv

end Test

end

end LemniscateSpectrum
