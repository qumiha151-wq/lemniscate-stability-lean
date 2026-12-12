import LengthGrowth.ActualFlow.ShortContact
import LengthGrowth.ActualFlow.ShortEuclidean
import LengthGrowth.ActualFlow.ShortEnvelope
import LengthGrowth.ActualFlow.ShortBudget
noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Matching Tail

open Budget
variable {α : ℝ} (H : RealPlanes.Root seedW α)

def control (i : ℕ) := if i < 30 then early else late H

theorem control_C (i : ℕ) : (control H i).C = Budget.cap i := by
  unfold control Budget.cap
  split <;> rfl

def radius (i : ℕ) := Z i * shot + D i
def forcing (i : ℕ) := eps i + 8 * radius i ^ 2

theorem radius_le {i : ℕ} (hi : i < 64) : radius i ≤ 1 / 10 := by
  obtain ⟨_,_,_,_,hz,_,hd⟩ := bounds i hi
  unfold radius shot
  linarith only [hz,hd]

def Prefix (Y : ℝ → State) :=
  ∀ i, i < 64 → ∀ s ∈ Icc (t i) (t (i+1)), LinearBound (control H i) Y (t i) s (mu i)

def Within (e : ℝ → V4) (w : ℝ) :=
  ∀ i, i < 64 → ∀ s ∈ Icc (t i) (t (i+1)), (control H i).rho (e s) < D i * w

/-- A single scalar recurrence handles size (weight 1) and normalized
Lipschitz control (weight equal to the parameter distance divided by R). -/
theorem passage {Y : ℝ → State} (pre : Prefix H Y) {w : ℝ} (hw : 0 < w)
    (e : ℝ → V4) (hc : Continuous e) (h₀ : e 0 = 0)
    (force : ∀ i, i < 64 → ∀ s ∈ Ioo (t i) (t (i+1)),
      (control H i).rho (e s) ≤ D i * w →
      ∃ v, HasDerivAt e v s ∧ ‖v - lin (Y s) (e s)‖ ≤ forcing i * w) :
    Within H e w := by
  have run (i : ℕ) (hi : i < 64) (start : (control H i).rho (e (t i)) ≤ incoming i*w) :
      ∀ s ∈ Icc (t i) (t (i+1)), (control H i).rho (e s) < D i*w := by
    have hε := (bounds i hi).2.2.1
    refine first_contact (bounds i hi).2.1
      (show 0 ≤ forcing i*w by unfold forcing; positivity) (pre i hi) ?_ e
        hc.continuousOn start (force i hi)
    rw [control_C]
    unfold forcing radius
    rw [←mul_assoc (_ * _) (_ + _) w, ←add_mul, ←mul_assoc]
    exact mul_lt_mul_of_pos_right (Budget.step i hi) hw
  intro i
  induction i with
  | zero =>
    intro hi
    apply run 0 hi
    rw [t_zero,h₀,Control.zero,show incoming 0 = 0 by rfl,zero_mul]
  | succ i ih =>
    intro hi
    have old := ih (by omega) (t (i+1))
      ⟨(bounds i (by omega)).1.le,le_rfl⟩
    apply run (i+1) hi
    · by_cases sw : i+1 = 30
      · have id : i = 29 := by omega
        subst i
        have hx := ((control H 29).lower _).trans old.le
        apply ((control H 30).upper _).trans
        rw [control_C,show Budget.cap 30 = 6 by rfl,show incoming 30 = 6*D 29 by rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left hx (by norm_num)
      · have eq : control H (i+1) = control H i := by
          unfold control
          split_ifs <;> first | rfl | omega
        rw [eq, incoming, if_neg (Nat.succ_ne_zero i), if_neg sw, Nat.add_sub_cancel]
        exact old.le

theorem Within.last_bound {e : ℝ → V4} {w : ℝ} (he : Within H e w)
    (hw : 0 ≤ w) : ‖e 48‖ ≤ 1 / 10^9 * w := by
  have h := bounds 63 (by decide)
  have g := he 63 (by decide) (t 64) ⟨h.1.le,le_rfl⟩
  rw [t_last] at g
  exact ((control H 63).lower _).trans
    (g.le.trans (mul_le_mul_of_nonneg_right h.2.2.2.2.2.2.le hw))

end LengthGrowth.RotatingFront.Short
