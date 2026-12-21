import LengthGrowth.TwoEnds.PairOutputs

/-! # A bounded moving inverse with independent loads and the same bound on both arms -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


variable {M : ArmModel a}

def ReferenceLaw (M : ArmModel a) (l m : ℝ) (g : Loads) (Y : PairFields) : Prop :=
  ArmReference M l g.1 Y.1 ∧ ArmReference M m g.2 Y.2

structure MovingInverse (l m w η C : ℝ) (D : Loads → PairFields → Prop) where
  S : Loads →L[ℝ] PairFields
  regular : ∀ g, Paired l m w η (S g)
  bound : ∀ g, PairBound (S g) (C * ‖g‖)
  equation : ∀ g, D g (S g)

variable {C : ℝ} {D₀ : Loads → PairFields → Prop}

theorem MovingInverse.norm (R : MovingInverse l m w η C D₀) (h : 0 ≤ C) : ‖R.S‖ ≤ C :=
  R.S.opNorm_le_bound h (fun g => (R.bound g).norm)

theorem MovingInverse.traces (R : MovingInverse l m w η C D₀) (g : Loads) :
    ∃ f k, Follows (R.S g).1 f ∧ Follows (R.S g).2 k ∧
      (∀ t, 0 ≤ t → MatchLow (f t) (k t)) ∧
      ∀ t, ‖(f t,k t)‖ ≤ C * ‖g‖ :=
  (R.bound g).paths (R.regular g).center

variable (c : ArmSolver M η) (r : Chart evenA η)
variable (P : SideWindows l a.w) (Q : SideWindows m a.w)

theorem recover_loads (hl : 5 ≤ l) (hm : 5 ≤ m) (hw : 0 ≤ a.w)
    (d : Correction c r P Q) (g : Loads) :
    ReferenceLaw M l m g (pairOutput c r P Q (d.S g)) := by
  obtain ⟨e,f⟩ := both_equations c r P Q (by linarith) (by linarith) hw d g
  exact ⟨side_reference P _ _ _ _ hl hw e,side_reference Q _ _ _ _ hm hw f⟩

def corrected (hf : Matching.Front a) {B : ℝ} (b : 0 ≤ B) (hb : ∀ t, ‖c.U t‖ ≤ B)
    (hl : 5 ≤ l) (hm : 5 ≤ m) (hw : 0 ≤ a.w) (d : Correction c r P Q) :
    MovingInverse l m a.w η (armBound c r B * 2) (ReferenceLaw M l m) where
  S := (pairOutput c r P Q).comp d.S
  regular g := pair_regular c r P Q hf hl hm hw _
  equation g := recover_loads c r P Q hl hm hw d g
  bound g := (pair_estimate c r P Q hb (by linarith) (by linarith) hw (d.S g)).enlarge (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (d.S.le_of_opNorm_le d.bound g) (armBound_nonneg c r b))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.MovingInverse.norm
#print axioms LengthGrowth.TwoEnds.MovingInverse.traces
#print axioms LengthGrowth.TwoEnds.recover_loads
#print axioms LengthGrowth.TwoEnds.corrected
