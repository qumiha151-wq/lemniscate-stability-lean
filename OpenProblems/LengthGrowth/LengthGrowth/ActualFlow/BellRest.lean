import LengthGrowth.ActualFlow.BellIdentity
import LengthGrowth.ActualFlow.BellFull
import LengthGrowth.ActualFlow.BellBudget
import LengthGrowth.ActualFlow.ReadTestCore

/-! The constant is independent of the length, time and both inputs.
The same estimates control every load in the ball, including zero. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}

private theorem normalize_cost (D C B η t R L : ℝ) :
    D/R^2*(1+Real.sqrt L)*Real.exp (-(2*η)*t) +
      C*(1+Real.sqrt L)*(B/R*Real.exp (-η*t))^2 =
    (D+C*B^2)/R^2*(1+Real.sqrt L)*Real.exp (-(2*η)*t) := by
  rw [mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-η*t) = -(2*η)*t by push_cast; ring]
  ring

theorem rest_uniform (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (hη : 0 < η) (hη' : η ≤ a.w/256) (K M N J ρ F T : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      S.restBounds G := by
  obtain ⟨A,B,hA,hB,hc⟩ := bvar_ball ha hw hD hη hη' K M N J ρ F T
  obtain ⟨C,hC,hf⟩ := bell_full hA
  obtain ⟨E,hE,he⟩ := tail_budget ha hw hD hη hη' K M N J ρ F T
  refine ⟨E+C*B^2,by positivity,?_⟩
  filter_upwards [hc,he,small_ball ha hw hD η K M N J ρ F T zero_lt_one]
    with R hc he hs S
  have hr := zero_lt_one.trans_le S.domain.long
  have p (g j : Forcing) (hg : ‖g‖ ≤ 1/R) (hj : ‖j‖ ≤ 1/R) :
      ∀ᵐ t ∂half,
                    let L := lengthAt R a.w t
                    let W := (E+C*B^2)/R^2*(1+Real.sqrt L)*Real.exp (-(2*η)*t)
                    endNorm L (S.rest g t) ≤ W ∧
                      endNorm L (S.rest g t - S.rest j t) ≤ W*(R*‖g-j‖) := by
    filter_upwards [hc S g j hg hj,he S g j hg hj,S.rest_open ha (fits (hs S).1 hg),
      S.rest_open ha (fits (hs S).1 hj)] with t u v e f
    have d := v.plus₂ (hf u)
    rw [normalize_cost] at d
    dsimp only
    have ee : EqOn (S.rest g t - S.rest j t)
        ((S.tailPart g t + (S.bvar g t).full) - (S.tailPart j t + (S.bvar j t).full))
        (Ioo 0 (lengthAt R a.w t)) :=
      fun _ hx => congrArg₂ (· - ·) (e hx) (f hx)
    rw [bell_norm_congr e,bell_norm_congr ee]
    exact ⟨d.left.bound,d.delta.bound⟩
  constructor
  · have h₀ : ‖(0:Forcing)‖ ≤ 1/R := by rw [norm_zero]; positivity
    filter_upwards [p 0 0 h₀ h₀] with t h using h.1
  intro g j hg hj
  filter_upwards [p g j hg hj] with t h
  exact h.2.trans_eq (by field_simp)

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.rest_uniform
