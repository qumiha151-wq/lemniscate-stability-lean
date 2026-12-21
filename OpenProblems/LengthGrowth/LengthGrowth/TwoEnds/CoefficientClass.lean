import LengthGrowth.TwoEnds.StateComparison

/-! # Uniform bounds and exponential stability for every smooth observable of the state -/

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


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

variable {f g : ℝ → ℝ → ℝ}

def Bounded (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A, 1 ≤ A → ∀ x ∈ Icc 0 A, |f A x| ≤ C

def Small (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A, 1 ≤ A → ∀ x ∈ Icc 0 A, |f A x| ≤ C * fast A

def coeff (a : Profile) (F : (Fin 4 → ℝ) → ℝ) (A x : ℝ) :=
  F (sample (truncated a A) x)

def full (a : Profile) (F : (Fin 4 → ℝ) → ℝ) (x : ℝ) := F (sample a.k x)

def clipped (a : Profile) (F : (Fin 4 → ℝ) → ℝ) (A x : ℝ) := core A x * full a F x

theorem observable (h : Matching.Front a) (k : ContDiff ℝ 1 F) :
    Bounded (coeff a F) ∧ Small (fun A x => coeff a F A x - full a F x) ∧
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 ≤ x →
      |full a F x - F (limitState a.w)| ≤ D * Real.exp (-(1/8)*x) := by
  obtain ⟨R,r,z,v⟩ := state_ball h
  have j := isCompact_closedBall (0 : Fin 4 → ℝ) R
  obtain ⟨M,m⟩ := j.exists_bound_of_continuousOn k.continuous.continuousOn
  obtain ⟨K,q⟩ := k.contDiffOn.exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _) j
  obtain ⟨C,c,e⟩ := state_change h
  obtain ⟨B,b,u⟩ := state_far h
  refine ⟨⟨|M|+1,by positivity,fun A hA x hx => ?_⟩,
    ⟨(K:ℝ)*C+1,by positivity,fun A hA x hx => ?_⟩,
    ⟨(K:ℝ)*B+1,by positivity,fun x hx => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (m _ (v A hA x hx)).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  · rw [← Real.norm_eq_abs]
    refine (q.norm_sub_le (v A hA x hx) (z x hx.1)).trans
      ((mul_le_mul_of_nonneg_left (e A hA x hx) K.coe_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (fast_pos A).le
  · rw [← Real.norm_eq_abs]
    refine (q.norm_sub_le (z x hx) r).trans
      ((mul_le_mul_of_nonneg_left (u x hx) K.coe_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.observable
