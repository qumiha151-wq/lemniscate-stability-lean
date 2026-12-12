import LengthGrowth.ActualFlow.ShortTriangular
import LengthGrowth.ActualFlow.ShortLinearized
import LengthGrowth.ActualFlow.ShortBalanced
noncomputable section
open scoped ContDiff
open Set Real
namespace LengthGrowth.RotatingFront
open Matching Tail

open MeasureTheory
namespace Quarter

theorem kernel_action (u v : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ r : ℝ, integralKernel u (s,r) * v r) =
    -2 * deriv u s * ∫ r in (0:ℝ)..s, (deriv (deriv u) r + u r^3)*v r := by
  let g := fun r => (deriv (deriv u) r + u r^3)*v r
  have eq : (fun r => integralKernel u (s,r) * v r) =
      (Ioo 0 s).indicator (fun r => (-2*deriv u s)*g r) := by
    funext r
    have ew : (s,r) ∈ wedge ↔ r ∈ Ioo 0 s := Iff.rfl
    unfold integralKernel triangle
    by_cases hr : r ∈ Ioo 0 s
    · rw [indicator_of_mem (ew.mpr hr),indicator_of_mem hr]
      exact mul_assoc _ _ _
    · rw [indicator_of_notMem (mt ew.mp hr),indicator_of_notMem hr,zero_mul]
  rw [eq,integral_indicator measurableSet_Ioo,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hs,integral_const_mul]

def c₂ (x : State) := 5/2 * (1-x 0^2)
def c₁ (x : State) := x 3 + x 4 - 7*x 0*x 1
def c₀ (x : State) := 5/2*(1-x 0^4) - 5*x 0*(x 2-x 0^3/2) - 2*x 1^2

def Decays (b : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → |iteratedDeriv n b s| ≤ C*exp (-(1/8)*s)

/-- Localization of the actual pointwise linearization. Compactness and
the domains of the unbounded operators are separate analytic steps. -/
structure Localized (a : Profile) : Prop where
  second : Decays (fun s => c₂ (profileState a s))
  first : Decays (fun s => c₁ (profileState a s))
  zeroth : Decays (fun s => c₀ (profileState a s))
  kernel : MemLp (integralKernel a.k) 2 (volume.prod volume)
  formula : ∀ (v : ℝ → ℝ) (s : ℝ), 0 ≤ s →
    linearized a.k v s - farOperator a.w v s =
      c₂ (profileState a s) * deriv (deriv v) s +
      c₁ (profileState a s) * deriv v s + c₀ (profileState a s) * v s +
      ∫ r : ℝ, integralKernel a.k (s,r) * v r

end Quarter
open Quarter

theorem Matching.Front.localized {a : Profile} (h : Matching.Front a) : Localized a := by
  refine ⟨?_,?_,?_,h.kernel_L2,?_⟩
  · exact fun n => h.observed_decay (g := c₂) (by unfold c₂; fun_prop)
      (by simp [equilibrium,c₂]) n
  · exact fun n => h.observed_decay (g := c₁) (by unfold c₁; fun_prop)
      (by change -a.w + a.w - 7*1*0 = 0; ring) n
  · exact fun n => h.observed_decay (g := c₀) (by unfold c₀; fun_prop)
      (by
        change (5:ℝ)/2*(1-1^4) - 5*1*(1/2-1^3/2) - 2*0^2 = 0
        norm_num) n
  · intro v s hs
    rw [far_difference,kernel_action a.k v hs,h.G_formula,a.k_second,a.k_first]
    simp [c₀,c₁,c₂,profileState]
    ring

/-- No profile, numerical data or decay assumptions are supplied. -/
theorem exists_stationary_front :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      (∀ m : ℕ, ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
        |a.k s-1| + |a.G s+a.w| +
          ∑ j ∈ Finset.range m, |iteratedDeriv (j+1) a.k s| ≤ C*exp (-(1/8)*s)) ∧
      Localized a := by
  obtain ⟨a,_,h,lo,hi,_⟩ := exists_balanced_front
  exact ⟨a,h,lo,hi,h.stationary,h.left_boundary.1,h.left_boundary.2,
    h.exponential_jet,h.localized⟩

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.exists_stationary_front
