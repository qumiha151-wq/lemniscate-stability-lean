import LengthGrowth.ActualFlow.StripAll
import LengthGrowth.ActualFlow.StripRhs

/-! The normal force, tangential drift and angular rate on a quarter.
Their parity at both ends is preserved to every spatial order. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

def arcF (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) : ℝ :=
  ((l t)⁻¹)^2 * stripJet (fun r => W r 0) 2 t z + (W t 0 z)^3/2

def arcA (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) : ℝ :=
  fixedDrift (l t) (W t) z - z * fixedDrift (l t) (W t) 1

def arcTurn (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) : ℝ :=
  -((l t)⁻¹)^3 * stripJet (fun r => W r 0) 3 t z -
    (3/2)*(l t)⁻¹*(W t 0 z)^2*W t 1 z + W t 0 z * arcA l W t z

namespace UnitFlow
variable {a T t R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem arcA_strip (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    Strip a T n true true (arcA l W) :=
  h.strip_drift ha (h.strip_all ha ht n).1 (h.strip_all ha ht n).2

theorem arcF_strip (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    Strip a T n true false (arcF l W) := by
  have hw := (h.strip_all ha ht n).1
  have hi := h.length.inv₀ (fun t => (zero_lt_one.trans_le (h.lower t)).ne')
  have hq : Strip a T n true false (stripJet (fun r => W r 0) 2) := by
    simpa using (h.strip_all ha ht (n+2)).1.jet (m := 2) (by omega)
  have hc := (hw.square.mul hw).scalar (continuous_const (y := (1/2:ℝ)))
  refine ((hq.scalar (hi.pow 2)).add hc).congr ?_
  intro t _ z _
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,arcF]
  ring

theorem arcTurn_strip (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    Strip a T n false true (arcTurn l W) := by
  obtain ⟨hw,hp⟩ := h.strip_all ha ht n
  have hi := h.length.inv₀ (fun t => (zero_lt_one.trans_le (h.lower t)).ne')
  have hr : Strip a T n false true (stripJet (fun r => W r 0) 3) := by
    simpa [Nat.even_iff] using (h.strip_all ha ht (n+3)).1.jet (m := 3) (by omega)
  have hc := (hw.square.mul hp).scalar ((continuous_const (y := (3/2:ℝ))).mul hi)
  refine (((hr.scalar (hi.pow 3).neg).sub hc).add (hw.mul (h.arcA_strip ha ht n))).congr ?_
  intro t _ z _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,Pi.neg_apply,arcTurn]
  ring

theorem arcF_cont (ha : 0 < a) (ht : a ≤ T) :
    ContinuousOn (Function.uncurry (arcF l W)) (Icc a T ×ˢ Icc (0:ℝ) 1) :=
  (h.arcF_strip ha ht 0).base.cont

theorem arcA_cont (ha : 0 < a) (ht : a ≤ T) :
    ContinuousOn (Function.uncurry (arcA l W)) (Icc a T ×ˢ Icc (0:ℝ) 1) :=
  (h.arcA_strip ha ht 0).base.cont

theorem arcTurn_cont (ha : 0 < a) (ht : a ≤ T) :
    ContinuousOn (Function.uncurry (arcTurn l W)) (Icc a T ×ˢ Icc (0:ℝ) 1) :=
  (h.arcTurn_strip ha ht 0).base.cont

theorem arcF_zero (ht : 0 < t) : arcF l W t 0 = 0 :=
  (h.arcF_strip ht le_rfl 0).base.left rfl t ⟨le_rfl,le_rfl⟩

theorem arcA_zero (ht : 0 < t) : arcA l W t 0 = 0 :=
  (h.arcA_strip ht le_rfl 0).base.left rfl t ⟨le_rfl,le_rfl⟩

theorem arcA_one (ht : 0 < t) : arcA l W t 1 = 0 :=
  (h.arcA_strip ht le_rfl 0).base.right rfl t ⟨le_rfl,le_rfl⟩

theorem arcTurn_one (ht : 0 < t) : arcTurn l W t 1 = 0 :=
  (h.arcTurn_strip ht le_rfl 0).base.right rfl t ⟨le_rfl,le_rfl⟩

#print axioms arcF_strip
#print axioms arcA_strip
#print axioms arcTurn_strip
#print axioms arcF_cont
#print axioms arcA_cont
#print axioms arcTurn_cont
#print axioms arcF_zero
#print axioms arcA_zero
#print axioms arcA_one
#print axioms arcTurn_one

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join
