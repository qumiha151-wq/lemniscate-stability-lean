import LengthGrowth.TwoEnds.ArmInputs

/-! # Addition of weighted weak equations and their zero-extended forcing terms -/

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

theorem test_sum {f g u : ℝ → H} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (e : u =ᵐ[volume] fun t => f t + g t) {φ : ℝ → ℝ} (c : Continuous φ)
    (s : HasCompactSupport φ) :
    (∫ t, φ t • u t) = (∫ t, φ t • f t) + ∫ t, φ t • g t := by
  rw [← integral_add (integrable_test hf c s) (integrable_test hg c s)]
  apply integral_congr_ae
  filter_upwards [e] with t et
  rw [et,smul_add]

theorem weak_sum {f g x y u v : ℝ → H}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hx : MemLp x 2 volume)
    (hy : MemLp y 2 volume) (a : Weak f x) (b : Weak g y)
    (h : u =ᵐ[volume] fun t => f t + g t) (k : v =ᵐ[volume] fun t => x t + y t) :
    Weak u v := by
  intro φ c s
  rw [test_sum hf hg h (c.continuous_deriv (by exact WithTop.coe_le_coe.mpr le_top)) s.deriv,
    test_sum hx hy k c.continuous s,a φ c s,b φ c s]
  abel

theorem data_add (f g : Forcing) :
    Edge.data (f+g) =ᵐ[volume] fun t => Edge.data f t + Edge.data g t := by
  have h := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_add f g)
  filter_upwards [h] with t ht
  unfold Edge.data
  by_cases p : t ∈ Ioi (0:ℝ)
  · simp only [indicator_of_mem p,ht p,Pi.add_apply]
  · simp only [indicator_of_notMem p,add_zero]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.weak_sum
#print axioms LengthGrowth.TwoEnds.data_add
