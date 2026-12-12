import LengthGrowth.ActualFlow.RotatingMotion
import LengthGrowth.ActualFlow.RotatingSlab

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Matching

theorem coord (x : State) (i : Fin 5) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

def jac (x v : State) : State :=
  ((1:ℝ)/8) • ![v 1, v 2 - 3/2*x 0^2*v 0, x 3*v 0 + x 0*v 3 + v 4,
                    -x 2*v 0-x 0*v 2, 0]

structure Box (x : State) : Prop where
  k : |x 0| ≤ 12/5
  f : |x 2| ≤ 2
  g : |x 3| ≤ 2

theorem jac_bound {x : State} (b : Box x) (u : State) : ‖jac x u‖ ≤ 11/8 * ‖u‖ := by
  rw [jac,norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)]
  suffices h : ‖(![u 1, u 2 - 3/2*x 0^2*u 0, x 3*u 0+x 0*u 3+u 4,
      -x 2*u 0-x 0*u 2, 0] : State)‖ ≤ 11*‖u‖ by linarith only [h]
  have pro (i j : Fin 5) {l : ℝ} (hb : |x i| ≤ l) : |x i*u j| ≤ l*‖u‖ := by
    rw [abs_mul]
    exact mul_le_mul hb (coord u j) (abs_nonneg _) ((abs_nonneg _).trans hb)
  have un := norm_nonneg u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (coord u 1).trans (by linarith only [un])
  · change |u 2 - 3/2*x 0^2*u 0| ≤ _
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
    have a := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b.k 2) (coord u 0)
      (abs_nonneg _) (by norm_num)
    linarith only [a,coord u 2,un]
  · change |x 3*u 0+x 0*u 3+u 4| ≤ _
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (coord u 4)).trans
    linarith only [pro 3 0 b.g, pro 0 3 b.k,un]
  · change |-x 2*u 0-x 0*u 2| ≤ _
    apply (abs_sub _ _).trans
    rw [neg_mul,abs_neg]
    linarith only [pro 2 0 b.f,pro 0 2 b.k,un]
  · exact (abs_zero (α := ℝ)).le.trans (by positivity)

private theorem cubic_lip {x y k d : ℝ} (hk : |k| ≤ 12/5)
    (hx : |x| ≤ 3/10^12) (hy : |y| ≤ 3/10^12) (hd : |x-y| ≤ d) :
    |(k+x)^3/2-(k+y)^3/2-3/2*k^2*(x-y)| ≤ 8/10^11*d := by
  have a : |x+y| ≤ 6/10^12 := (abs_add_le _ _).trans (by linarith)
  have t := mul_le_mul hk a (abs_nonneg _) (by norm_num)
  have bx := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have by' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have xy := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  have h : |(3*(k*(x+y))+x^2+x*y+y^2)/2| ≤ 8/10^11 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [t,bx,by',xy]
  rw [show (k+x)^3/2-(k+y)^3/2-3/2*k^2*(x-y) =
     ((3*(k*(x+y))+x^2+x*y+y^2)/2)*(x-y) by ring, abs_mul]
  exact mul_le_mul h hd (abs_nonneg _) (by norm_num)

theorem jac_remainder {x : State} (b : Box x) (u v : State)
    (hu : ‖u‖ ≤ 3/10^12) (hv : ‖v‖ ≤ 3/10^12) :
    ‖field (x+u)-field (x+v)-jac x (u-v)‖ ≤ 1/10^11*‖u-v‖ := by
  let d := ‖u-v‖
  have hd : 0 ≤ d := norm_nonneg _
  have prod (i j : Fin 5) : |u i*u j-v i*v j| ≤ 8/10^11*d := by
    rw [show u i*u j-v i*v j = u i*(u j-v j)+(u i-v i)*v j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have c (j : Fin 5) : |u j-v j| ≤ d := coord (u-v) j
    have a := mul_le_mul ((coord u i).trans hu) (c j) (abs_nonneg _) (by norm_num)
    have e := mul_le_mul (c i) ((coord v j).trans hv) (abs_nonneg _) hd
    linarith only [a,e,hd]
  have cub := cubic_lip b.k ((coord u 0).trans hu) ((coord v 0).trans hv)
    (show |u 0-v 0| ≤ d from coord (u-v) 0)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [field,motion,jac, -one_div, -neg_mul]
  · rw [show 1/8*(x 1+u 1) - 1/8*(x 1+v 1) - 1/8*(u 1-v 1) = 0 by ring, abs_zero]
    positivity
  · rw [show 1/8*((x 2+u 2)-(x 0+u 0)^3/2) - 1/8*((x 2+v 2)-(x 0+v 0)^3/2) -
        1/8*(u 2-v 2-3/2*x 0^2*(u 0-v 0)) =
        -(((x 0+u 0)^3/2-(x 0+v 0)^3/2-3/2*x 0^2*(u 0-v 0))/8) by ring,
        abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    unfold d at cub
    linarith only [cub]
  · rw [show 1/8*((x 0+u 0)*(x 3+u 3)+(x 4+u 4)) - 1/8*((x 0+v 0)*(x 3+v 3)+(x 4+v 4)) -
        1/8*(x 3*(u 0-v 0)+x 0*(u 3-v 3)+(u 4-v 4)) =
        (u 0*u 3-v 0*v 3)/8 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith only [prod 0 3]
  · rw [show 1/8*(1/2-(x 0+u 0)*(x 2+u 2)) - 1/8*(1/2-(x 0+v 0)*(x 2+v 2)) -
        1/8*(-x 2*(u 0-v 0)-x 0*(u 2-v 2)) =
        -((u 0*u 2-v 0*v 2)/8) by ring,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith only [prod 0 2]
 
end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.jac_remainder
