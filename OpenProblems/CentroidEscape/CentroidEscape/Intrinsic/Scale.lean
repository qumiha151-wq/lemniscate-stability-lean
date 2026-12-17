import CentroidEscape.Intrinsic.Harmonics

/-! The common rational grid and physical time. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real
set_option exponentiation.threshold 8192

/-- Every inequality on the long arc uses this same test. A positive
integer d is the common denominator and u is only one evaluation. -/
def Test (n : ℕ) (d u H : ℤ) : Prop :=
  digit high n u * H^2 ≤ d^2

instance (n : ℕ) (d u H : ℤ) : Decidable (Test n d u H) := by unfold Test; infer_instance

def tol (H : ℤ) : ℝ := 10000/H

theorem Test.bound {n : ℕ} {d m u H : ℤ} {x y t : ℝ}
    (h : Test n d u H) (hp : 0 < d) (hh : 0 < H)
    (hn : 0 < n) (hw : n ≤ 4000) (hs : m^2 < high/2)
    (a : Mark high (phase t) n m u x)
    (he : x = (d:ℝ)*y) : |y| ≤ tol H := by
  have pd : 0 < (d:ℝ) := by exact_mod_cast hp
  have p : 0 < (H:ℝ) := by exact_mod_cast hh
  have v : (digit high n u:ℝ) * (H:ℝ)^2 ≤ (d:ℝ)^2 := by unfold Test at h; exact_mod_cast h
  have hv : (digit high n u:ℝ) ≤ ((d:ℝ)/H)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact v
  have b := a.small high_ok hn hs (phase_norm _) (by positivity) hv
  rw [he,abs_mul,abs_of_pos pd] at b
  have b' : (2*(n:ℝ)+1) ≤ 10000 := by
    have hn' : (n:ℝ) ≤ 4000 := by exact_mod_cast hw
    linarith
  apply le_of_mul_le_mul_left _ pd
  exact b.trans ((mul_le_mul_of_nonneg_right b' (by positivity)).trans
    (by unfold tol; exact le_of_eq (by ring)))

def Light (xs : List ℤ) : Prop := xs.length ≤ width+1 ∧ total xs ≤ 5*grid
instance (xs : List ℤ) : Decidable (Light xs) := by unfold Light; infer_instance

def draw (xs : List ℤ) (t : ℝ) := mode 0 xs t / grid
def rise (xs : List ℤ) (t : ℝ) := speed 0 xs t / grid

abbrev Signal (t : ℝ) (u : ℤ) (v : ℝ) :=
  Mark high (phase t) width (10*grid) u (grid*v)
abbrev Slope (t : ℝ) (u : ℤ) (v : ℝ) :=
  Mark high (phase t) width (2^22*grid) u (grid*v)

theorem Light.signal {a : List ℤ} (h : Light a) (t : ℝ) : Signal t (val a) (draw a t) := by
  have p : (grid:ℝ) ≠ 0 := by exact_mod_cast grid_pos.ne'
  unfold Signal draw
  rw [mul_div_cancel₀ _ p]
  exact (marks a t h.1).1.enlarge (by linarith only [h.2])

theorem Light.slope {a : List ℤ} (h : Light a) (t : ℝ) : Slope t (dif a) (rise a t) := by
  have p : (grid:ℝ) ≠ 0 := by exact_mod_cast grid_pos.ne'
  unfold Slope rise
  rw [mul_div_cancel₀ _ p]
  refine (marks a t h.1).2.enlarge ?_
  exact (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)).trans (by decide +kernel)

theorem Light.bound {a : List ℤ} (h : Light a) (t : ℝ) : |draw a t| ≤ 10 := by
  have p : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
  have v := (h.signal t).norm (phase_norm _)
  rw [abs_mul,abs_of_pos p] at v
  push_cast at v
  exact le_of_mul_le_mul_left (v.trans_eq (mul_comm ..)) p

theorem draw_deriv (xs : List ℤ) (t : ℝ) :
    HasDerivAt (draw xs) (drift t * rise xs t) t := by
  apply ((dmode 0 xs t).div_const (grid:ℝ)).congr_deriv
  simp [rise,mul_div_assoc]

end

section

open Real
set_option exponentiation.threshold 8192

def factor : ℝ := 15/8
def terminal : ℝ := 15/2
def clock (t : ℝ) := factor*(2+wave 1 t)
theorem clock_zero : clock 0 = 0 := by norm_num [clock,wave_start]
theorem clock_stop : clock π = terminal := by norm_num [clock,wave_stop,factor,terminal]
theorem clock_deriv (t : ℝ) : HasDerivAt clock (drift t * factor) t := by
  apply (((wave_deriv 1 t).const_add 2).const_mul factor).congr_deriv
  simp only [second,Nat.cast_one]
  ring

theorem drift_hi (t : ℝ) : drift t ≤ 2 := by
  unfold drift
  linarith only [Real.sin_le_one (π-t)]

theorem drift_pos {t : ℝ} (h : t ∈ Set.Ioo 0 π) : 0 < drift t := by
  unfold drift
  rw [sin_pi_sub]
  exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi h.1 h.2)

def E : ℤ := word width
def Q : ℤ := grid*E
theorem E_mark (t : ℝ) : Mark high (phase t) width 1 E 1 := by
  simpa only [E,word_spec,abs_one,one_mul,Int.cast_one] using Mark.const high (phase t) width 1

theorem Q_mark (t : ℝ) : Mark high (phase t) width grid Q grid := by
  simpa only [Q,E,word_spec,abs_of_pos grid_pos] using
    Mark.const high (phase t) width grid

theorem constant_mark {a : ℤ} (h : |a| ≤ 10*grid) (t : ℝ) :
    Signal t (a*E) (a/(grid:ℝ)) := by
  have p : (grid:ℝ) ≠ 0 := by exact_mod_cast grid_pos.ne'
  unfold Signal E
  rw [mul_div_cancel₀ _ p,word_spec]
  exact (Mark.const ..).enlarge h

end

end CentroidEscape.Intrinsic
