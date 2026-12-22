import Migration.Carrier.Orbit.PhysicalChannels

/-! # The slope has weak control while the other twenty-two real coordinates have strong control -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

variable (h : 0 ≤ C) (v : 0 ≤ L)

def pairOut (S : Solver D N a b j C L J) (i : Column) (P : Pair a b) : Pair a b :=
  fun k => channel S i (P k)

def price (C L : ℝ) := cost C L + C

include h v

theorem price_nn : 0 ≤ price C L := add_nonneg (cost_nn h v) h

omit v in
theorem price_le : cost C L ≤ price C L := le_add_of_nonneg_right h

theorem regular_column (t : steep i = false) (p : Strong N j P M) :
    Strong N j (pairOut S i P) (price C L * M) := by
  have e : factor N i = 1 := by simp [factor,t]
  have n := S.positive
  have w := mul_le_mul_of_nonneg_right (price_le (L:=L) h) p.nn
  apply Coupled.small n
  · have b := channel_cap S i h v p.base
    rw [e,one_mul,mul_left_comm] at b
    exact b.enlarge (mul_le_mul_of_nonneg_left w (by positivity))
  · have b := channel_cap S i h v p.total
    rw [e,one_mul] at b
    exact b.enlarge w
  have b := channel_mass S i h v (p.total.sub p.base) (p.integrate n)
  rw [e,one_mul,channel_sub S i p.total p.base] at b
  exact b.enlarge w

theorem slope_column (t : steep i = true) (p : Strong N j P M) :
    Weak N j (pairOut S i P) (price C L*M) := by
  have e : factor N i = (N:ℝ) := by simp [factor,t]
  have n := S.positive
  have w := mul_le_mul_of_nonneg_right (price_le (L:=L) h) p.nn
  have g := channel_cap S i h v p.base
  rw [e,mul_left_comm (cost C L),mul_inv_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)] at g
  refine ⟨by rw [one_mul]; exact g.enlarge w,?_,?_⟩
  · have b := channel_peak S i h (p.total.sub p.base) (p.integrate n) t
    rw [channel_sub S i p.total p.base] at b
    have u := g.add b
    rw [add_sub_cancel,← add_mul] at u
    exact u
  have b := channel_mass S i h v (p.total.sub p.base) (p.integrate n)
  rw [e,channel_sub S i p.total p.base] at b
  rw [mul_one]
  exact b.enlarge (mul_le_mul_of_nonneg_left w (by positivity))

end

/-! ## Taking physical real parts without losing the estimates or additivity -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

variable (h : 0 ≤ C) (v : 0 ≤ L)

theorem paired_real (k : Coupled N j ρ P M) : Coupled N j ρ (re P) M := by
  have t : re P = (1/2:ℂ) • (P + star P) := by
    funext i x
    change ((P i x).re:ℂ) = 1/2 * (P i x + conj (P i x))
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
    ring
  rw [t,show M = ‖(1/2:ℂ)‖ * (M+M) by norm_num; ring]
  exact (k.add k.conjugate).smul _

def coordinate (S : Solver D N a b j C L J) (P : Pair a b) (i : Column) :=
  re (pairOut S i P)

theorem coordinate_sub (p : Strong N j P M) {R : ℝ} (q : Strong N j Q R) :
    coordinate S (P-Q) i = coordinate S P i - coordinate S Q i := by
  rw [coordinate,coordinate,coordinate,← re_sub]
  congr 1
  funext k
  cases k
  · exact channel_sub S i p.base q.base
  exact channel_sub S i p.total q.total

theorem coordinate_zero : coordinate S 0 i = 0 := by
  have z := Coupled.zero (a:=a) (b:=b) N j (N:ℝ)⁻¹
  have e := coordinate_sub S i z z
  rwa [sub_self,sub_self] at e

include h v

theorem ordinary (p : Strong N j P M) (w : steep i = false) :
    Strong N j (coordinate S P i) (price C L*M) :=
  paired_real (regular_column S i h v w p)

theorem exceptional (p : Strong N j P M) (w : steep i = true) :
    Weak N j (coordinate S P i) (price C L*M) :=
  paired_real (slope_column S i h v w p)

theorem every_column (p : Strong N j P M) : Weak N j (coordinate S P i) (price C L*M) := by
  cases r : steep i
  · exact (ordinary S i h v p r).strong_weak S.positive
  exact exceptional S i h v p r

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.regular_column
#print axioms MigrationGeometry.Carrier.Orbit.slope_column
#print axioms MigrationGeometry.Carrier.Orbit.paired_real
#print axioms MigrationGeometry.Carrier.Orbit.coordinate_sub
#print axioms MigrationGeometry.Carrier.Orbit.ordinary
#print axioms MigrationGeometry.Carrier.Orbit.exceptional
