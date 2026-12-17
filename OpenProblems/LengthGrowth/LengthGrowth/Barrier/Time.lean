import LengthGrowth.Barrier.Harmonics

/-! The common grid, test precision and time variable. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real
set_option exponentiation.threshold 8192

/-- Every inequality on the long arc uses this same test. A positive
integer d is the common denominator and u is only one evaluation. -/
def Test (n : ℕ) (d u : ℤ) : Prop :=
  digit high n u * 10^56 ≤ d^2

instance (n : ℕ) (d u : ℤ) : Decidable (Test n d u) := by unfold Test; infer_instance

def tol : ℝ := 1/10^24

theorem Test.bound {n : ℕ} {d m u : ℤ} {x y t : ℝ}
    (h : Test n d u) (hp : 0 < d)
    (hn : 0 < n) (hw : n ≤ 4000) (hs : m^2 < high/2)
    (a : Mark high (phase t) n m u x)
    (he : x = (d:ℝ)*y) : |y| ≤ tol := by
  have pd : 0 < (d:ℝ) := by exact_mod_cast hp
  have v : (digit high n u:ℝ) * 10^56 ≤ (d:ℝ)^2 := by unfold Test at h; exact_mod_cast h
  have hv : (digit high n u:ℝ) ≤ ((d:ℝ)/10^28)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    norm_num
    linarith only [v]
  have b := a.small high_ok hn hs (phase_norm _) (by positivity) hv
  rw [he,abs_mul,abs_of_pos pd] at b
  have b' : (2*(n:ℝ)+1) ≤ 10000 := by
    have hn' : (n:ℝ) ≤ 4000 := by exact_mod_cast hw
    linarith
  apply le_of_mul_le_mul_left _ pd
  exact b.trans ((mul_le_mul_of_nonneg_right b' (by positivity)).trans (by unfold tol; exact le_of_eq (by ring)))

def Light (xs : List ℤ) : Prop := xs.length ≤ width+1 ∧ total xs ≤ 4*grid
instance (xs : List ℤ) : Decidable (Light xs) := by unfold Light; infer_instance

def draw (xs : List ℤ) (t : ℝ) := mode 0 xs t / grid
def rise (xs : List ℤ) (t : ℝ) := speed 0 xs t / grid

abbrev Signal (t : ℝ) (u : ℤ) (v : ℝ) :=
  Mark high (phase t) width (8*grid) u (grid*v)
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

theorem Light.bound {a : List ℤ} (h : Light a) (t : ℝ) : |draw a t| ≤ 8 := by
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

def clock (t : ℝ) := 16 + 12*wave 1 t + 2*(wave 1 t)^2
def factor (t : ℝ) := 12 + 4*wave 1 t

theorem clock_zero : clock 0 = 0 := by norm_num [clock,wave_start]
theorem clock_stop : clock π = 48 := by norm_num [clock,wave_stop]

theorem clock_deriv (t : ℝ) : HasDerivAt clock (drift t * factor t) t := by
  have d := wave_deriv 1 t
  apply (((d.const_mul 12).const_add 16).add ((d.pow 2).const_mul 2)).congr_deriv
  simp only [factor,second,Nat.cast_one]
  ring

theorem factor_lo (t : ℝ) : 4 ≤ factor t := by
  simp only [factor,wave,Nat.cast_one,one_mul]
  linarith only [Real.neg_one_le_cos (π-t)]

theorem factor_hi (t : ℝ) : factor t ≤ 20 := by
  simp only [factor,wave,Nat.cast_one,one_mul]
  linarith only [Real.cos_le_one (π-t)]

theorem drift_pos {t : ℝ} (h : t ∈ Set.Ioo 0 π) : 0 < drift t := by
  unfold drift
  rw [sin_pi_sub]
  exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi h.1 h.2)

def E : ℤ := word width
def Q : ℤ := grid*E
def L : ℤ := 12*E + 4*(word (width+1)+word (width-1))

theorem E_mark (t : ℝ) : Mark high (phase t) width 1 E 1 := by
  simpa only [E,word_spec,abs_one,one_mul,Int.cast_one] using Mark.const high (phase t) width 1

theorem Q_mark (t : ℝ) : Mark high (phase t) width grid Q grid := by
  simpa only [Q,E,word_spec,abs_of_pos grid_pos] using
    Mark.const high (phase t) width grid

theorem L_mark (t : ℝ) : Mark high (phase t) width 20 L (factor t) := by
  have m := ((E_mark t).scalar 12).add ((wave_mark (j:=1) (N:=width) t high_ok
      (by decide)).scalar 4)
  unfold L factor
  rw [word_spec,word_spec]
  unfold pair at m
  norm_num at m
  exact m

theorem constant_mark {a : ℤ} (h : |a| ≤ 8*grid) (t : ℝ) :
    Signal t (a*E) (a/(grid:ℝ)) := by
  have p : (grid:ℝ) ≠ 0 := by exact_mod_cast grid_pos.ne'
  unfold Signal E
  rw [mul_div_cancel₀ _ p,word_spec]
  exact (Mark.const ..).enlarge h

end

end LengthGrowth.Barrier
