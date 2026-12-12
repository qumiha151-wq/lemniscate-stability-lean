import LengthGrowth.ActualFlow.JoinFieldBounds

/-! Uniform bounds for both charts after correction. The constants depend
on the fixed charts, cutoff and speed, but not on the initial length. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge

set_option maxHeartbeats 750000

variable {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ}

/-- Include the time-slice estimate together with both space-time estimates. -/
def budget (c : Chart A η) : ℝ :=
  1 + ‖c.P‖ + 2 * ‖c.Q‖ + (1 + |η|) * ‖c.P‖

theorem budget_pos (c : Chart A η) : 0 < budget c := by
  unfold budget
  positivity

theorem budget_bounds (c : Chart A η) {f g : Forcing} (hf : ‖f‖ ≤ 2 * ‖g‖) (t : ℝ) :
    ‖c.P f‖ + ‖c.Q f‖ + ‖c.U t f‖ ≤ 2 * budget c * ‖g‖ := by
  have h := add_le_add (add_le_add (c.P.le_opNorm f) (c.Q.le_opNorm f))
    ((c.U t).le_of_opNorm_le (c.bound t) f)
  refine h.trans ?_
  calc
    _ = (‖c.P‖ + ‖c.Q‖ + (‖c.Q‖ + (1 + |η|) * ‖c.P‖)) * ‖f‖ := by ring
    _ ≤ budget c * (2 * ‖g‖) := by
      refine mul_le_mul ?_ hf (norm_nonneg _) (budget_pos c).le
      unfold budget
      linarith
    _ = 2 * budget c * ‖g‖ := by ring

variable {a w : ℝ} {K : D →L[ℂ] H}

def fieldBudget (c : Chart (farL w + K) η) (r : Chart evenA η) : ℝ :=
  (1 + 40 * bound + 41 * |w| * bound) * (2 * (budget c + budget r))

theorem fieldBudget_pos (c : Chart (farL w + K) η) (r : Chart evenA η) :
    0 < fieldBudget c r := by
  have hb := bound_nonneg
  exact mul_pos (by positivity) (mul_pos zero_lt_two (add_pos (budget_pos c) (budget_pos r)))

private theorem combine (w : ℝ) {X Y Z B : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hz : 0 ≤ Z) (hb : X + Y + Z ≤ B) :
    40 * bound * X + (Y + 41 * |w| * bound * X) + 4 * bound * Z ≤
      (1 + 40 * bound + 41 * |w| * bound) * B := by
  let C := 1 + 40 * bound + 41 * |w| * bound
  have h := bound_nonneg
  have hp : 0 ≤ 41 * |w| * bound := by positivity
  have hc : 1 ≤ C := by unfold C; linarith only [h,hp]
  have ha : 40 * bound + 41 * |w| * bound ≤ C := by unfold C; linarith
  have ht : 4 * bound ≤ C := by unfold C; linarith only [h,hp]
  calc
    _ = (40 * bound + 41 * |w| * bound) * X + 1 * Y + 4 * bound * Z := by ring
    _ ≤ C * X + C * Y + C * Z := add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha hx)
      (mul_le_mul_of_nonneg_right hc hy)) (mul_le_mul_of_nonneg_right ht hz)
    _ = C * (X + Y + Z) := by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left hb (zero_le_one.trans hc)

variable {c : Chart (farL w + K) η} {r : Chart evenA η} {L : ℝ → ℝ}

/-- The sum of one spatial component, the time component, and the trace
bound uses a single constant for every admissible initial length. -/
theorem Coupled.total_bound (l : Coupled w η a K c r) (R : Reflect L) (d : Cuts L a w)
    (b : Localized L domain) (e : Localized L evenDomain)
    (ha : 1 ≤ a) (g : Forcing) (i : Fin 5) (t : ℝ) :
    ‖spaceField R b e (c.P (l.left g)) (r.P (l.right g)) i‖ +
      ‖timeField R d e (c.P (l.left g)) (c.Q (l.left g)) (r.P (l.right g)) (r.Q (l.right g))‖ +
      4 * bound * (‖c.U t (l.left g)‖ + ‖r.U t (l.right g)‖) ≤ fieldBudget c r * ‖g‖ := by
  let f := l.left g
  let j := l.right g
  have hl := budget_bounds c (f:=f) (g:=g) (l.left.le_of_opNorm_le l.left_bound g) t
  have hr := budget_bounds r (f:=j) (g:=g) (l.right.le_of_opNorm_le l.right_bound g) t
  have hs := space_norm R b e (c.P f) (r.P j) i
  have ht := time_norm R d e ha (c.P f) (c.Q f) (r.P j) (r.Q j)
  refine (add_le_add_left (add_le_add hs ht) _).trans ?_
  rw [fieldBudget,mul_assoc _ (2 * (budget c + budget r)) ‖g‖]
  refine combine w (X:=‖c.P f‖ + ‖r.P j‖) (Y:=‖c.Q f‖ + ‖r.Q j‖)
    (Z:=‖c.U t f‖ + ‖r.U t j‖) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  change ‖c.P f‖ + ‖r.P j‖ + (‖c.Q f‖ + ‖r.Q j‖) +
    (‖c.U t f‖ + ‖r.U t j‖) ≤ 2 * (budget c + budget r) * ‖g‖
  linarith only [hl,hr]

theorem Coupled.field_bound (l : Coupled w η a K c r) (R : Reflect L) (d : Cuts L a w)
    (b : Localized L domain) (e : Localized L evenDomain)
    (ha : 1 ≤ a) (g : Forcing) (i : Fin 5) :
    ‖spaceField R b e (c.P (l.left g)) (r.P (l.right g)) i‖ +
      ‖timeField R d e (c.P (l.left g)) (c.Q (l.left g)) (r.P (l.right g)) (r.Q (l.right g))‖ ≤
      fieldBudget c r * ‖g‖ := by
  have hb := bound_nonneg
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hb)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))) (l.total_bound R d b e ha g i 0)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.budget_bounds
#print axioms LengthGrowth.RotatingFront.Rows.Join.Coupled.total_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.Coupled.field_bound
