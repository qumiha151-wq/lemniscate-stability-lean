import CentroidEscape.ShortFixed
import CentroidEscape.ShortTime
import CentroidEscape.ShortCube
import CentroidEscape.ShortMatrix

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem eval_at (p : Three) : F p = G p (p 2) := rfl

theorem average_time (p q : Three) :
    ((1/2:ℝ) • (p+q)) 2 = (p 2+q 2)/2 := by
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

/-- Midpoint control of the full shooting map, including the varying end time. -/
theorem full_mid {p q : Three} (hp : p ∈ window) (hq : q ∈ window) :
    ‖F ((1/2:ℝ) • (p+q)) - (1/2:ℝ) • (F p + F q)‖ ≤ 3*10^13 * ‖p-q‖^2 := by
  let t := (p 2+q 2)/2
  have ht : t ∈ Icc 0 U := by
    dsimp only [t]
    rw [← average_time]
    exact time_in (midpoint_in hp hq)
  have bounds : |p 2-t| ≤ ‖p-q‖ ∧ |q 2-t| ≤ ‖p-q‖ := by
    have h := abs_le.mp (param_lip (p:=p) (q:=q))
    dsimp [t]
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [h.1,h.2,norm_nonneg (p-q)]
  let R := fun x : Three => G x (x 2)-G x t-(x 2-t) • W x t
  have rem (x : Three) (hx : x ∈ window) (hd : |x 2-t| ≤ ‖p-q‖) :
      ‖R x‖ ≤ 1024*‖p-q‖^2 := by
    have b := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at b
    exact (time_remainder x ht (time_in hx)).trans (mul_le_mul_of_nonneg_left b (by norm_num))
  let E := G ((1/2:ℝ) • (p+q)) t - (1/2:ℝ) • (G p t+G q t)
  let V := (p 2-t) • (W p t-W q t)
  have iv : ‖V‖ ≤ 4000000000 * ‖p-q‖^2 := by
    rw [show V=(p 2-t) • (W p t-W q t) by rfl,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul bounds.1 (space_velocity hp hq ht) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by ring)
  have idn : F ((1/2:ℝ) • (p+q)) - (1/2:ℝ) • (F p + F q) =
      E-(1/2:ℝ) • (R p+R q+V) := by
    rw [eval_at,average_time,eval_at,eval_at]
    dsimp only [E,R,V,t]
    module
  rw [idn]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have e : ‖E‖ ≤ 21*10^12 * ‖p-q‖^2 := fixed_mid hp hq ht
  linarith only [rem p hp bounds.1,rem q hq bounds.2,e,iv,
    norm_add_le (R p) (R q),norm_add_le (R p+R q) V,sq_nonneg ‖p-q‖]

def improve (p : Three) := p-B (F p)

theorem midpoint_control : Chord.Control improve seed δ (6*10^13) := by
  refine ⟨delta_pos,by norm_num,?_,?_⟩
  · exact continuousOn_id.sub (B.continuous.comp_continuousOn F_cont)
  intro p hp q hq
  have e : improve ((1/2:ℝ) • (p+q)) - (1/2:ℝ) • (improve p+improve q) =
      -B (F ((1/2:ℝ) • (p+q)) - (1/2:ℝ) • (F p+F q)) := by
    simp only [improve,map_sub,map_smul,map_add,smul_sub,smul_add]
    abel
  rw [e,norm_neg]
  refine (norm_B _).trans ?_
  linarith only [full_mid hp hq]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.full_mid
#print axioms CentroidEscape.Short.midpoint_control
