import CentroidEscape.Intrinsic.Closing

/-! Exact dyadic evaluation at the second marked point. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

theorem first_value (l : List ℤ) : draw l 0 = (first l:ℝ)/grid := by
  rw [draw,(ends l 0).1,first]

theorem last_value (l : List ℤ) : draw l π = (last l:ℝ)/grid := by
  rw [draw,(ends l 0).2,last]

theorem sample_exists : ∃ t ∈ Icc (0:ℝ) π, wave 1 t = 3/16 := by
  have hc : Continuous (wave 1) :=
    continuous_iff_continuousAt.mpr fun t => (wave_deriv 1 t).continuousAt
  exact intermediate_value_Icc pi_pos.le hc.continuousOn (by
    rw [wave_start,wave_stop]; constructor <;> norm_num)

theorem sample_time {t : ℝ} (ht : wave 1 t = 3/16) :
    clock t = 35*terminal/64 := by rw [clock,ht]; norm_num [factor,terminal]

theorem next_wave (j : ℕ) (t : ℝ) :
    wave (j+2) t = wave 1 t * wave (j+1) t - wave j t := by
  have a : (j:ℝ)*(π-t) = (↑(j+1:ℕ):ℝ)*(π-t)-(π-t) := by push_cast; ring
  have b : (↑(j+2:ℕ):ℝ)*(π-t) = (↑(j+1:ℕ):ℝ)*(π-t)+(π-t) := by push_cast; ring
  simp only [wave,Nat.cast_one,one_mul]
  rw [a,b,cos_add,cos_sub ((↑(j+1:ℕ):ℝ)*(π-t)) (π-t)]
  ring

def readAt : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | x :: l, a, b => x*a*16^(l.length+1) + readAt l b (3*b-256*a)

def probe (l : List ℤ) := readAt l 2 3
def baseAt (l : List ℤ) := grid*16^l.length

theorem readAt_exact {t : ℝ} (h : wave 1 t = 3/16) (l : List ℤ)
    {j : ℕ} {D : ℝ} {a b : ℤ} (ha : (a:ℝ) = D*wave j t)
    (hb : (b:ℝ) = (D*16)*wave (j+1) t) :
    (readAt l a b:ℝ) = D*16^l.length * mode j l t := by
  induction l generalizing j D a b with
  | nil => simp [readAt,mode,mix]
  | cons x l ih =>
    have n : ((3*b-256*a:ℤ):ℝ) = D*16*16*wave (j+1+1) t := by
      push_cast
      rw [next_wave j t,h,ha,hb]
      ring
    rw [readAt,Int.cast_add,ih hb n]
    unfold mode
    rw [mix]
    push_cast
    rw [ha,List.length_cons,pow_succ]
    ring

theorem at_probe {t : ℝ} (h : wave 1 t = 3/16) (l : List ℤ) :
    draw l t = (probe l:ℝ)/baseAt l := by
  have a := readAt_exact h l (j:=0) (D:=1) (a:=2) (b:=3)
    (by norm_num [wave]) (by norm_num [h])
  have p : (grid:ℝ) ≠ 0 := by exact_mod_cast grid_pos.ne'
  rw [draw,probe,baseAt,a]
  push_cast
  field_simp

end

end CentroidEscape.Intrinsic
