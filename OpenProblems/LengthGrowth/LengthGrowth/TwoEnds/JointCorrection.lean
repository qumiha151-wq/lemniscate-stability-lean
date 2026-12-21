import LengthGrowth.TwoEnds.SideLoads

/-! # A simultaneous correction on the product of the two moving forcing spaces -/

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

variable {m : ℝ} {M : ArmModel a}
variable (c : ArmSolver M η) (r : Chart evenA η)
variable (P : SideWindows l a.w) (Q : SideWindows m a.w)

theorem invert_half {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (h : ‖T‖ ≤ 1/2) :
    ∃ S : X →L[ℝ] X, ‖S‖ ≤ 2 ∧ ∀ g, S g + T (S g) = g := by
  obtain ⟨S,h₁,_,_⟩ := Drift.forcing_inverse T (h.trans (by norm_num))
  have e (g) : S g + T (S g) = g := DFunLike.congr_fun h₁ g
  refine ⟨S,?_,e⟩
  apply S.opNorm_le_bound (by norm_num)
  intro g
  have k := norm_sub_le g (T (S g))
  rw [← eq_sub_iff_add_eq.mpr (e g)] at k
  linarith only [k,T.le_of_opNorm_le h (S g)]

structure Correction where
  S : Loads →L[ℝ] Loads
  bound : ‖S‖ ≤ 2
  right : ∀ g, (S g).1 + oneError c r P Q (S g) = g.1
  left : ∀ g, (S g).2 + oneError c r Q P (S g).swap = g.2

theorem joint_correction (ha : Matching.Front a) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ l m, N ≤ l → N ≤ m →
      ∀ (P : SideWindows l a.w) (Q : SideWindows m a.w), Nonempty (Correction c r P Q) := by
  obtain ⟨J,j⟩ := front_realization ha
  have hw : 0 ≤ a.w := by linarith [ha.freq.1]
  have e := centerCost_pos c r
  obtain ⟨N,n,k⟩ := side_error_small (M.free_compact j) hw
    (show 0 < (1/2)/centerCost c r by positivity)
  refine ⟨N,n,fun u v hu hv A B => ?_⟩
  obtain ⟨S,b,d⟩ := invert_half (bothErrors c r A B)
    (bothErrors_bound c r A B (k u hu A) (k v hv B))
  exact ⟨S,b,fun g => congrArg Prod.fst (d g),fun g => congrArg Prod.snd (d g)⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.invert_half
#print axioms LengthGrowth.TwoEnds.joint_correction
