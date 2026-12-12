import LengthGrowth.ActualFlow.JoinMirror
import LengthGrowth.ActualFlow.JoinField
import LengthGrowth.ActualFlow.EdgeLinearTrace

/-! Reflection on positive-time forcing with a continuous moving endpoint. -/

noncomputable section
open MeasureTheory Filter

namespace LengthGrowth.RotatingFront.Rows.Join

structure Reflect (L : ℝ → ℝ) where
  T : Forcing →L[ℂ] Forcing
  bound : ‖T‖ ≤ 1
  formula : ∀ g : Forcing, ∀ᵐ t ∂half,
    ⇑(T g t) =ᵐ[half] fun x => if x < L t then g t (L t-x) else 0
  real : ∀ g, Edge.realLoad (T g) = T (Edge.realLoad g)
  twice : ∀ g : Forcing, ∀ᵐ t ∂half,
    ⇑(T (T g) t) =ᵐ[half] fun x => if x < L t then g t x else 0

theorem mirror_real (L : ℝ) (f : H) : realH (mirror L f) = mirror L (realH f) := by
  apply Lp.ext
  filter_upwards [realH_ae (mirror L f), mirror_ae L f, mirror_ae L (realH f),
    mirror_eventually L (realH_ae f)] with x hr hf hm he
  rw [hr,hf,hm]
  by_cases h : x < L
  · rw [if_pos h, if_pos h, he h]
  · simp [h]

theorem reflect {L : ℝ → ℝ} (hc : Continuous L) : Nonempty (Reflect L) := by
  obtain ⟨T,hb,he⟩ := family (fun t => mirror (L t))
    (fun f => (mirror_continuous f).comp hc) zero_le_one (fun t => mirror_bound (L t))
  refine ⟨⟨T,hb,fun g => ?_,fun g => ?_,fun g => ?_⟩⟩
  · filter_upwards [he g] with t ht
    rw [ht]
    exact mirror_ae (L t) (g t)
  · apply Lp.ext
    filter_upwards [Edge.realLoad_ae (T g), he g, he (Edge.realLoad g),
      Edge.realLoad_ae g] with t h₀ h₁ h₂ h₃
    rw [h₀,h₁,h₂,h₃,mirror_real]
  · filter_upwards [he (T g),he g] with t h₀ h₁
    rw [h₀,h₁]
    exact mirror_twice (L t) (g t)

theorem Reflect.cube {L : ℝ → ℝ} (R : Reflect L) (g : Forcing) :
    R.T (R.T (R.T g)) = R.T g := by
  apply Lp.ext
  filter_upwards [R.twice (R.T g),R.formula g] with t ht hf
  apply Lp.ext
  filter_upwards [ht,hf] with x hx h
  rw [hx]
  by_cases hi : x < L t
  · rw [if_pos hi]
  · rw [if_neg hi, h, if_neg hi]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.reflect
#print axioms LengthGrowth.RotatingFront.Rows.Join.Reflect.cube
