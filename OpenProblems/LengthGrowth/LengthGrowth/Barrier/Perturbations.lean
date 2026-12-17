import LengthGrowth.Barrier.Cubic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Both shooting directions and the exact defect equation. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

abbrev Param := Fin 2 → ℝ

def values (v : Lines) (t : ℝ) : FourVec :=
  ![draw v.k t,draw v.p t,draw v.f t,draw v.g t]
def rates (v : Lines) (t : ℝ) : FourVec :=
  ![rise v.k t,rise v.p t,rise v.f t,rise v.g t]
def freq (v : Lines) : ℝ := v.w / grid

theorem values_deriv (v : Lines) (t : ℝ) :
    HasDerivAt (values v) (drift t • rates v t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact draw_deriv v.k t
  · exact draw_deriv v.p t
  · exact draw_deriv v.f t
  · exact draw_deriv v.g t

theorem values_continuous (v : Lines) : Continuous (values v) :=
  continuous_iff_continuousAt.mpr fun t => (values_deriv v t).continuousAt

theorem squareSum_lower (v : Lines) (t : ℝ) (i : Fin 4) :
    (values v t i)^2 ≤ squareSum v t := by
  unfold squareSum sq4
  fin_cases i <;> simp [values] <;>
    linarith! only [sq_nonneg (draw v.k t),sq_nonneg (draw v.p t),
      sq_nonneg (draw v.f t),sq_nonneg (draw v.g t)]

def columns (a b : FourVec) (p : Param) := p 0 • a + p 1 • b

theorem columns_sub (a b : FourVec) (p q : Param) :
    columns a b p - columns a b q = columns a b (p-q) := by
  simp only [columns,Pi.sub_apply,sub_smul]
  abel

theorem pair_coord (p : Param) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i

theorem columns_bound {a b : FourVec} (p : Param) {x y : ℝ}
    (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖columns a b p‖ ≤ ‖p‖*x + ‖p‖*y := by
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul (pair_coord p 0) ha (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (pair_coord p 1) hb (norm_nonneg _) (norm_nonneg _))

theorem spread_bound (v w : Lines) (t : ℝ) (p : Param) :
    ‖columns (values v t) (values w t) p‖ ≤ ‖p‖ * spread v w t := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (spread_nn ..))).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (spread_nn ..))
  rw [sq_abs,mul_pow,spread_sq]
  let a := values v t i
  let b := values w t i
  have hp (j : Fin 2) : (p j)^2 ≤ ‖p‖^2 := sq_le_sq.mpr
    (by rw [abs_of_nonneg (norm_nonneg p)]; exact pair_coord p j)
  have e : a^2+b^2 ≤ squareSum v t+squareSum w t :=
    add_le_add (squareSum_lower ..) (squareSum_lower ..)
  change (p 0*a+p 1*b)^2 ≤ _
  linear_combination sq_nonneg (p 0*b-p 1*a) +
    (a^2+b^2)*(hp 0) + (a^2+b^2)*(hp 1) + 2*‖p‖^2*e

def predicted (y v w : Lines) (p : Param) (t : ℝ) :=
  values y t + columns (values v t) (values w t) p
def frequency (y v w : Lines) (p : Param) := freq y + p 0*freq v + p 1*freq w

theorem predicted_deriv (y v w : Lines) (p : Param) (t : ℝ) :
    HasDerivAt (predicted y v w p)
      (drift t • (rates y t + columns (rates v t) (rates w t) p)) t := by
  apply ((values_deriv y t).add (((values_deriv v t).const_smul (p 0)).add
    ((values_deriv w t).const_smul (p 1)))).congr_deriv
  unfold columns
  module

end

section

def vectorField (a : FourVec) (a₄ : ℝ) : FourVec :=
  ![a 1,a 2-a 0^3/2,a 0*a 3+a₄,1/2-a 0*a 2]
def variation (a z : FourVec) (η : ℝ) : FourVec :=
  ![z 1,z 2-3/2*a 0^2*z 0,a 3*z 0+a 0*z 3+η,(-a 2)*z 0-a 0*z 2]

def missed (y : Lines) (t : ℝ) :=
  factor t • vectorField (values y t) (freq y) - rates y t
def linearMiss (y v : Lines) (t : ℝ) :=
  factor t • variation (values y t) (values v t) (freq v) - rates v t
def defect (y v w : Lines) (p : Param) (t : ℝ) :=
  missed y t + columns (linearMiss y v t) (linearMiss y w t) p

variable {y v w : Lines} {r : List ℤ}

theorem missed_small (a : Bounded y) (b : Principal y) (t : ℝ) :
    ‖missed y t‖ ≤ tol := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := principal_estimate a b t
  unfold missed
  apply le_four <;> rw [Pi.sub_apply,abs_sub_comm]
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem linearMiss_small (a : Bounded y) (b : Bounded v) (c : Response y v) (t : ℝ) :
    ‖linearMiss y v t‖ ≤ tol := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := response_estimate a b c t
  unfold linearMiss
  apply le_four <;> rw [Pi.sub_apply,abs_sub_comm]
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem Sound.defect_size (h : Sound y v w r) {p : Param} (hp : ‖p‖ ≤ shot) (t : ℝ) :
    ‖defect y v w p t‖ ≤ 3/2*tol := by
  have l := columns_bound p (linearMiss_small h.core h.left h.a t)
    (linearMiss_small h.core h.right h.b t)
  apply (norm_add_le ..).trans
  apply (add_le_add (missed_small h.core h.state t) l).trans
  unfold shot at hp
  unfold tol
  linarith only [hp]

def ratio (p q : Param) := ‖p-q‖/shot

theorem ratio_nonneg (p q : Param) : 0 ≤ ratio p q :=
  div_nonneg (norm_nonneg _) shot_pos.le

theorem ratio_pos {p q : Param} (h : p ≠ q) : 0 < ratio p q :=
  div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) shot_pos

theorem ratio_mul (p q : Param) : ratio p q * shot = ‖p-q‖ := div_mul_cancel₀ _ shot_pos.ne'

theorem Sound.defect_lip (h : Sound y v w r) (p q : Param) (t : ℝ) :
    ‖defect y v w p t - defect y v w q t‖ ≤ ratio p q * (3/2*tol) := by
  unfold defect
  rw [add_sub_add_left_eq_sub,columns_sub]
  apply (columns_bound (p-q) (linearMiss_small h.core h.left h.a t)
    (linearMiss_small h.core h.right h.b t)).trans
  unfold ratio shot tol
  linarith only [norm_nonneg (p-q)]

end

section

/-- A path in the trigonometric variable, with frequency held fixed. -/
structure Orbit (y v w : Lines) (p : Param) (u : ℝ → FourVec) : Prop where
  start : u 0 = predicted y v w p 0
  derivative : ∀ t : ℝ, HasDerivAt u
    ((drift t * factor t) • vectorField (u t) (frequency y v w p)) t

def deviation (y v w : Lines) (p : Param) (u : ℝ → FourVec) (t : ℝ) :=
  u t - predicted y v w p t

def forcing (y v w : Lines) (p : Param) (u : ℝ → FourVec) (t : ℝ) :=
  defect y v w p t + factor t • remainder (draw y.k t) (u t - values y t)

theorem expand_field (a b c x : FourVec) (p : Param) (h j l : ℝ) :
    vectorField x (h + p 0*j + p 1*l) =
      action (a 0) (a 2) (a 3) (x - (a + columns b c p)) +
        (vectorField a h + columns (variation a b j) (variation a c l) p +
          remainder (a 0) (x-a)) := by
  apply eq_four <;>
    simp [vectorField,action,columns,remainder,variation] <;> ring!

theorem action_sub (y : Lines) (t : ℝ) (a b : FourVec) :
    A y t (a - b) = A y t a - A y t b := by
  apply eq_four <;> simp [A,action] <;> ring!

variable {y v w : Lines} {p q : Param} {u x : ℝ → FourVec}

theorem Orbit.deviation_zero (h : Orbit y v w p u) : deviation y v w p u 0 = 0 :=
  sub_eq_zero.mpr h.start

theorem Orbit.deviation_continuous (h : Orbit y v w p u) :
    Continuous (deviation y v w p u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((h.derivative t).sub (predicted_deriv y v w p t)).continuousAt

theorem Orbit.equation (h : Orbit y v w p u) (t : ℝ) :
    HasDerivAt (deviation y v w p u)
      (drift t • (factor t • A y t (deviation y v w p u t) + forcing y v w p u t)) t := by
  apply ((h.derivative t).sub (predicted_deriv y v w p t)).congr_deriv
  unfold frequency
  rw [expand_field (values y t) (values v t) (values w t)]
  change (drift t * factor t) • (A y t (deviation y v w p u t) +
      (vectorField (values y t) (freq y) + columns
        (variation (values y t) (values v t) (freq v))
        (variation (values y t) (values w t) (freq w)) p +
        remainder (draw y.k t) (u t-values y t))) - _ = _
  unfold forcing defect missed linearMiss columns
  module

theorem Orbit.difference (h : Orbit y v w p u) (g : Orbit y v w q x) (t : ℝ) :
    HasDerivAt (deviation y v w p u - deviation y v w q x)
      (drift t • (factor t • A y t ((deviation y v w p u - deviation y v w q x) t) +
        (forcing y v w p u t - forcing y v w q x t))) t := by
  apply ((h.equation t).sub (g.equation t)).congr_deriv
  rw [Pi.sub_apply,action_sub]
  module

end

end LengthGrowth.Barrier
