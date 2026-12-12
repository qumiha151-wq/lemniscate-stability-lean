import LengthGrowth.ActualFlow.CorrectorMassTransport
import LengthGrowth.ActualFlow.CorrectorMass
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Corrector
set_option maxHeartbeats 800000

structure UnitMass (R M : ℝ) (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 4 w
  outside : ∀ y : ℝ, y < R/4 ∨ R/2 < y → w =ᶠ[𝓝 y] 0
  mass : (∫ y in (0:ℝ)..R, w y) = 1
  response : ∀ C : ℝ, (∫ y in (0:ℝ)..R, (C-Real.cos y)*w y) = C
  size : ∀ y : ℝ, ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n w y| ≤ M*R⁻¹
  slow : ∀ y : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 4 → |iteratedDeriv n w y| ≤ M*(R⁻¹)^2

theorem uniform_mass :
    ∃ (ζ : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      ∀ R : ℝ, 1 ≤ R → UnitMass R M (massMode (window ζ R⁻¹)) := by
  obtain ⟨ζ,m,hζ,hm,hs,hi,hb⟩ := exists_cutoff
  refine ⟨ζ,2*m,by positivity,fun R hR => ?_⟩
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hq := inv_pos.mpr hp
  have hl := inv_le_one_of_one_le₀ hR
  have cal := mass_calibration hζ hs hi hq
  rw [inv_inv] at cal
  refine ⟨mass_smooth (window_smooth hζ R⁻¹),?_,cal.1,cal.2,?_,?_⟩
  · intro y hy
    apply mass_support hs
    rw [inv_mul_eq_div]
    exact hy.imp (fun k => (div_lt_iff₀ hp).mpr (by linarith))
      (fun k => (lt_div_iff₀ hp).mpr (by linarith))
  · exact fun y n hn => (mass_bound hζ hb hq hl y 0 n (Nat.zero_le _) hn).trans_eq (by ring)
  · exact fun y n hj hn => (mass_bound hζ hb hq hl y 1 n hj hn).trans_eq (by ring)

def observables (R : ℝ) (c v : ℝ → ℝ) : ℝ × ℝ :=
  (∫ x in (0:ℝ)..R, v x, ∫ x in (0:ℝ)..R, c x * v x)

theorem reverse_observables {R C : ℝ} {w c : ℝ → ℝ}
    (hs : ∀ y : ℝ, y < R/4 ∨ R/2 < y → w =ᶠ[𝓝 y] 0)
    (hc : ∀ x ∈ Icc (R/2) (3*R/4), c x = C - Real.cos (R-x)) :
    observables R c (fun x => w (R-x)) =
      (∫ y in (0:ℝ)..R, w y, ∫ y in (0:ℝ)..R, (C-Real.cos y)*w y) := by
  let F := fun y => (C-Real.cos y)*w y
  have e : (fun x => c x*w (R-x)) = fun x => F (R-x) := by
    funext x
    by_cases hx : x ∈ Icc (R/2) (3*R/4)
    · rw [hc x hx]
    · have hy : R-x < R/4 ∨ R/2 < R-x := by
        by_contra! h
        exact hx ⟨by linarith [h.2],by linarith [h.1]⟩
      simp only [F,(hs _ hy).eq_of_nhds,Pi.zero_apply,mul_zero]
  unfold observables
  rw [e,intervalIntegral.integral_comp_sub_left F R,intervalIntegral.integral_comp_sub_left w R,
    sub_self,sub_zero]

/-- The two columns form a triangular matrix with determinant one.
There is no dependence on the sign of the turning number. -/
theorem exact_columns {R M N C : ℝ} {w v c : ℝ → ℝ}
    (hw : UnitMass R M w) (hv : Normalized R N v)
    (hc : ∀ x ∈ Icc (R/2) (3*R/4), c x = C - Real.cos (R-x)) (ω : ℝ) :
    observables R c (fast w R ω 0) = (1,C) ∧
      observables R c (transported v R ω 0) = (0,1) := by
  have ew : fast w R ω 0 = fun x => w (R-x) := by funext x; simp [fast]
  have ev : transported v R ω 0 = fun x => v (R-x) := by funext x; simp [transported]
  rw [ew,ev,reverse_observables hw.outside hc,reverse_observables hv.outside hc,
    hw.mass,hw.response,hv.mass,hv.response]
  exact ⟨rfl,rfl⟩

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.uniform_mass
#print axioms LengthGrowth.RotatingFront.Corrector.exact_columns
