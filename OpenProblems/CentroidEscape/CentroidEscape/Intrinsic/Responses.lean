import CentroidEscape.Intrinsic.Cubic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Three directions normalized in target coordinates. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

abbrev Param := Fin 3 → ℝ

def values (v : Lines) (t : ℝ) : FourVec :=
  ![draw v.k t,draw v.p t,draw v.f t,draw v.g t]
def rates (v : Lines) (t : ℝ) : FourVec :=
  ![rise v.k t,rise v.p t,rise v.f t,rise v.g t]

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

theorem values_norm {v : Lines} (h : Bounded v) (t : ℝ) : ‖values v t‖ ≤ 10 :=
  le_four (h.1.bound t) (h.2.1.bound t) (h.2.2.1.bound t) (h.2.2.2.1.bound t)

theorem coord (p : Param) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def columns (a b c : E) (p : Param) := p 0 • a + p 1 • b + p 2 • c

def Family.predict (s : Family) (p : Param) (f : Lines → E) :=
  f s.y + columns (f s.a) (f s.b) (f s.c) p

theorem columns_sub (a b c : E) (p q : Param) :
    columns a b c p - columns a b c q = columns a b c (p-q) := by
  simp only [columns,Pi.sub_apply,sub_smul]
  abel

theorem columns_bound {a b c : E} (p : Param) {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) :
    ‖columns a b c p‖ ≤ 3*R*‖p‖ := by
  have one (i) (v : E) (h : ‖v‖ ≤ R) : ‖p i • v‖ ≤ ‖p‖*R := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (coord p i) h (norm_nonneg _) (norm_nonneg _)
  refine (norm_add_le ..).trans ?_
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  linarith only [one 0 a ha,one 1 b hb,one 2 c hc]

theorem Family.shift (s : Family) (p : Param) (f : Lines → E) {R : ℝ}
    (a : ‖f s.a‖ ≤ R) (b : ‖f s.b‖ ≤ R) (c : ‖f s.c‖ ≤ R) :
    ‖s.predict p f - f s.y‖ ≤ 3*R*‖p‖ := by
  rw [Family.predict,add_sub_cancel_left]
  exact columns_bound p a b c

theorem Family.pair (s : Family) (p q : Param) (f : Lines → E) {R : ℝ}
    (a : ‖f s.a‖ ≤ R) (b : ‖f s.b‖ ≤ R) (c : ‖f s.c‖ ≤ R) :
    ‖s.predict p f - s.predict q f‖ ≤ 3*R*‖p-q‖ := by
  rw [Family.predict,Family.predict,add_sub_add_left_eq_sub,columns_sub]
  exact columns_bound (p-q) a b c

end

def predicted (s : Family) (p : Param) (t : ℝ) := s.predict p (fun v => values v t)
def angleGuess (s : Family) (p : Param) (t : ℝ) := s.predict p (fun v => draw v.h t)
def coeff (s : Family) (p : Param) : ℝ := s.predict p constant

theorem predicted_deriv (s : Family) (p : Param) (t : ℝ) : HasDerivAt (predicted s p)
    (drift t • s.predict p (fun v => rates v t)) t := by
  apply ((values_deriv s.y t).add ((((values_deriv s.a t).const_smul (p 0)).add
    ((values_deriv s.b t).const_smul (p 1))).add
    ((values_deriv s.c t).const_smul (p 2)))).congr_deriv
  unfold Family.predict columns
  module

theorem angleGuess_deriv (s : Family) (p : Param) (t : ℝ) :
    HasDerivAt (angleGuess s p) (drift t * s.predict p (fun v => rise v.h t)) t := by
  apply ((draw_deriv s.y.h t).add ((((draw_deriv s.a.h t).const_mul (p 0)).add
    ((draw_deriv s.b.h t).const_mul (p 1))).add
    ((draw_deriv s.c.h t).const_mul (p 2)))).congr_deriv
  simp only [Family.predict,columns,smul_eq_mul]
  ring

end

section

def vectorField (x : FourVec) (d : ℝ) : FourVec :=
  ![x 1,x 2-x 0^3/2,x 0*x 3,d-x 0*x 2]
def variation (x z : FourVec) (d : ℝ) : FourVec :=
  ![z 1,z 2-3/2*x 0^2*z 0,x 3*z 0+x 0*z 3,d-(x 2*z 0+x 0*z 2)]

def missed (y : Lines) (t : ℝ) :=
  factor • vectorField (values y t) (constant y) - rates y t
def linearMiss (y v : Lines) (t : ℝ) :=
  factor • variation (values y t) (values v t) (constant v) - rates v t
def angleMiss (v : Lines) (t : ℝ) := factor*draw v.k t-rise v.h t

def defect (s : Family) (p : Param) (t : ℝ) := missed s.y t +
  columns (linearMiss s.y s.a t) (linearMiss s.y s.b t) (linearMiss s.y s.c t) p
def angleDefect (s : Family) (p : Param) (t : ℝ) := s.predict p (fun v => angleMiss v t)

variable {y v : Lines} {s : Family}

theorem Main.missed_small (m : Main y) (t : ℝ) : ‖missed y t‖ ≤ centralTol := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := principal_estimate m.size m.state t
  unfold missed
  apply le_four <;> rw [Pi.sub_apply,abs_sub_comm]
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem Column.linearMiss_small (m : Main y) (h : Column y v) (t : ℝ) :
    ‖linearMiss y v t‖ ≤ columnTol := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := response_estimate m.size h.size h.response t
  unfold linearMiss
  apply le_four <;> rw [Pi.sub_apply,abs_sub_comm]
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem Main.angleMiss_small (m : Main y) (t : ℝ) : ‖angleMiss y t‖ ≤ centralTol := by
  rw [angleMiss,Real.norm_eq_abs,abs_sub_comm]
  exact (principal_estimate m.size m.state t).2.2.2.2

theorem Column.angleMiss_small (m : Main y) (h : Column y v) (t : ℝ) :
    ‖angleMiss v t‖ ≤ columnTol := by
  rw [angleMiss,Real.norm_eq_abs,abs_sub_comm]
  exact (response_estimate m.size h.size h.response t).2.2.2.2

def ratio (p q : Param) := ‖p-q‖/shot

theorem ratio_nonneg (p q : Param) : 0 ≤ ratio p q :=
  div_nonneg (norm_nonneg _) shot_pos.le

theorem ratio_pos {p q : Param} (h : p ≠ q) : 0 < ratio p q :=
  div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) shot_pos

theorem ratio_mul (p q : Param) : ratio p q * shot = ‖p-q‖ := div_mul_cancel₀ _ shot_pos.ne'

theorem residual_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : E} {p : Param} (hp : ‖p‖ ≤ shot) (ha : ‖a‖ ≤ centralTol)
    (hb : ‖b‖ ≤ columnTol) (hc : ‖c‖ ≤ columnTol) (hd : ‖d‖ ≤ columnTol) :
    ‖a + columns b c d p‖ ≤ 4*centralTol := by
  apply (norm_add_le ..).trans
  apply (add_le_add ha (columns_bound p hb hc hd)).trans
  unfold shot at hp
  unfold centralTol columnTol
  linarith only [hp]

theorem residual_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {b c d : E} (p q : Param)
    (hb : ‖b‖ ≤ columnTol) (hc : ‖c‖ ≤ columnTol) (hd : ‖d‖ ≤ columnTol) :
    ‖a + columns b c d p - (a + columns b c d q)‖ ≤ ratio p q * (4*centralTol) := by
  rw [add_sub_add_left_eq_sub,columns_sub]
  apply (columns_bound (p-q) hb hc hd).trans
  unfold ratio shot centralTol columnTol
  linarith only [norm_nonneg (p-q)]

theorem Sound.defect_size (h : Sound s) {p : Param} (hp : ‖p‖ ≤ shot) (t : ℝ) :
    ‖defect s p t‖ ≤ 4*centralTol :=
  residual_size hp (h.main.missed_small t) (h.left.linearMiss_small h.main t)
    (h.mid.linearMiss_small h.main t) (h.right.linearMiss_small h.main t)

theorem Sound.defect_lip (h : Sound s) (p q : Param) (t : ℝ) :
    ‖defect s p t - defect s q t‖ ≤ ratio p q * (4*centralTol) :=
  residual_lip (missed s.y t) p q (h.left.linearMiss_small h.main t)
    (h.mid.linearMiss_small h.main t) (h.right.linearMiss_small h.main t)

theorem Sound.angle_size (h : Sound s) {p : Param} (hp : ‖p‖ ≤ shot) (t : ℝ) :
    ‖angleDefect s p t‖ ≤ 4*centralTol :=
  residual_size hp (h.main.angleMiss_small t) (h.left.angleMiss_small h.main t)
    (h.mid.angleMiss_small h.main t) (h.right.angleMiss_small h.main t)

theorem Sound.angle_lip (h : Sound s) (p q : Param) (t : ℝ) :
    ‖angleDefect s p t - angleDefect s q t‖ ≤ ratio p q * (4*centralTol) :=
  residual_lip (angleMiss s.y t) p q (h.left.angleMiss_small h.main t)
    (h.mid.angleMiss_small h.main t) (h.right.angleMiss_small h.main t)

end

section

/-- One family of exact curves at the chosen clock. The angle is a
passive integral and contributes no term to the four-dimensional cost. -/
structure Orbits (s : Family) where
  u : Param → ℝ → FourVec
  θ : Param → ℝ → ℝ
  start : ∀ p, u p 0 = predicted s p 0
  angle0 : ∀ p, θ p 0 = angleGuess s p 0
  derivative : ∀ p t, HasDerivAt (u p)
    ((drift t * factor) • vectorField (u p t) (coeff s p)) t
  turn : ∀ p t, HasDerivAt (θ p) (drift t * factor * u p t 0) t

theorem expand_field (a b c d x : FourVec) (p : Param) (h i j l : ℝ) :
    vectorField x (h + columns i j l p) =
      action (a 0) (a 2) (a 3) (x - (a + columns b c d p)) +
        (vectorField a h + columns (variation a b i) (variation a c j) (variation a d l) p +
          remainder (a 0) (x-a)) := by
  apply eq_four <;>
    simp [vectorField,action,columns,remainder,variation] <;> ring!

theorem action_sub (y : Lines) (t : ℝ) (a b : FourVec) :
    A y t (a - b) = A y t a - A y t b := by
  apply eq_four <;> simp [A,action] <;> ring!

namespace Orbits
variable {s : Family} (z : Orbits s)

def deviation (p : Param) (t : ℝ) := z.u p t - predicted s p t
def angleError (p : Param) (t : ℝ) := z.θ p t - angleGuess s p t
def increment (p : Param) (t : ℝ) := z.u p t - values s.y t
def forcing (p : Param) (t : ℝ) :=
  defect s p t + factor • remainder (draw s.y.k t) (z.increment p t)

theorem deviation_zero (p : Param) : z.deviation p 0 = 0 :=
  sub_eq_zero.mpr (z.start p)

theorem angle_zero (p : Param) : z.angleError p 0 = 0 :=
  sub_eq_zero.mpr (z.angle0 p)

theorem deviation_continuous (p : Param) : Continuous (z.deviation p) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((z.derivative p t).sub (predicted_deriv s p t)).continuousAt

theorem equation (p : Param) (t : ℝ) :
    HasDerivAt (z.deviation p)
      (drift t • (factor • A s.y t (z.deviation p t) + z.forcing p t)) t := by
  apply ((z.derivative p t).sub (predicted_deriv s p t)).congr_deriv
  unfold coeff Family.predict
  rw [expand_field (values s.y t) (values s.a t) (values s.b t) (values s.c t)]
  change (drift t * factor) • (A s.y t (z.deviation p t) +
      (vectorField (values s.y t) (constant s.y) + columns
        (variation (values s.y t) (values s.a t) (constant s.a))
        (variation (values s.y t) (values s.b t) (constant s.b))
        (variation (values s.y t) (values s.c t) (constant s.c)) p +
        remainder (draw s.y.k t) (z.increment p t))) - _ = _
  unfold forcing defect missed linearMiss columns
  module

theorem difference (p q : Param) (t : ℝ) :
    HasDerivAt (z.deviation p - z.deviation q)
      (drift t • (factor • A s.y t ((z.deviation p - z.deviation q) t) +
        (z.forcing p t - z.forcing q t))) t := by
  apply ((z.equation p t).sub (z.equation q t)).congr_deriv
  rw [Pi.sub_apply,action_sub]
  module

theorem angle_equation (p : Param) (t : ℝ) :
    HasDerivAt (z.angleError p)
      (drift t * (factor * z.deviation p t 0 + angleDefect s p t)) t := by
  apply ((z.turn p t).sub (angleGuess_deriv s p t)).congr_deriv
  simp [deviation,angleDefect,angleMiss,predicted,Family.predict,columns,values]
  ring!

end Orbits

end

end CentroidEscape.Intrinsic
