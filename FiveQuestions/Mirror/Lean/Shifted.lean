module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Normalized first-harmonic transfer between the shifted chart and
the real disk. The unknown functions may have zeros away from the real axis. -/
public noncomputable section
namespace FiveQuestions.Shifted

open Metric

theorem response {E J H G V U X Y : ℂ} (hh : H ≠ 0)
    (hV : H*V = 2*E) (hU : U = -2*J+G*V)
    (he : H*X = 2*E*Y) :
    X = V*Y ∧ -2*J*Y+G*X = U*Y := by
  have ht : X = V*Y := by
    apply mul_left_cancel₀ hh
    rw [he, ← mul_assoc, hV]
  exact ⟨ht, by rw [ht,hU]; ring⟩

theorem remove_mean (c a b z : ℂ) :
    (c+a*z+b)-(c-a*z+b) = 2*a*z := by ring

theorem half_size {p z : ℂ} {e : ℝ} (h : ‖p-z‖ ≤ e) (he : 2*e ≤ ‖z‖) :
    ‖z‖/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 3*‖z‖/2 := by
  have ht := abs_le.mp ((abs_norm_sub_norm_le p z).trans h)
  constructor <;> linarith only [ht.1, ht.2, he]

theorem two_nonzero {L B D Z U V : ℂ} {e : ℝ}
    (hL : 2*e < ‖L‖) (hB : 4*e < ‖B‖)
    (h1 : ‖L + U*D‖ ≤ e) (h2 : ‖B-Z+V*D‖ ≤ e)
    (hv : 4*‖V*D‖ ≤ ‖B‖) :
    D ≠ 0 ∧ Z ≠ 0 ∧ ‖L‖/2 ≤ ‖U*D‖ ∧ ‖B‖/2 ≤ ‖Z‖ := by
  have hn := (norm_nonneg _).trans h1
  have hd : ‖L‖/2 ≤ ‖U*D‖ := by
    have h' : ‖U*D-(-L)‖ ≤ e := by rw [sub_neg_eq_add,add_comm]; exact h1
    have ha := (half_size h' (by rw [norm_neg]; exact hL.le)).1
    rwa [norm_neg] at ha
  have hb : ‖B‖/2 ≤ ‖Z‖ := by
    apply (half_size (p:=Z) (z:=B) (e:=e+‖V*D‖) ?_ ?_).1
    · rw [norm_sub_rev,show B-Z = B-Z+V*D-V*D by ring]
      exact (norm_sub_le _ _).trans (add_le_add_left h2 _)
    · linarith only [hB,hv]
  refine ⟨?_, ?_, hd, hb⟩
  · intro hz
    rw [hz,mul_zero,norm_zero] at hd
    linarith only [hn,hL,hd]
  · intro hz
    rw [hz,norm_zero] at hb
    linarith only [hn,hB,hb]

theorem transfer {L B D Z U V : ℂ → ℂ} {ρ e : ℝ} {r : ℂ}
    (hd : DiffContOnCl ℂ (fun z => L z + U z*D z) (ball (0:ℂ) ρ))
    (hb : DiffContOnCl ℂ (fun z => B z - Z z + V z*D z) (ball (0:ℂ) ρ))
    (he : ∀ z ∈ sphere (0:ℂ) ρ, ‖L z + U z*D z‖ ≤ e ∧ ‖B z-Z z+V z*D z‖ ≤ e)
    (hr : r ∈ ball (0:ℂ) ρ)
    (hL : 2*e < ‖L r‖) (hB : 4*e < ‖B r‖)
    (hv : 4*‖V r*D r‖ ≤ ‖B r‖) :
    D r ≠ 0 ∧ Z r ≠ 0 ∧ ‖L r‖/2 ≤ ‖U r*D r‖ ∧ ‖B r‖/2 ≤ ‖Z r‖ := by
  apply two_nonzero hL hB _ _ hv
  · exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      (fun z hz => (he z (frontier_ball_subset_sphere hz)).1) (subset_closure hr)
  · exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hb
      (fun z hz => (he z (frontier_ball_subset_sphere hz)).2) (subset_closure hr)

#print axioms response
#print axioms remove_mean
#print axioms half_size
#print axioms two_nonzero
#print axioms transfer
end FiveQuestions.Shifted
