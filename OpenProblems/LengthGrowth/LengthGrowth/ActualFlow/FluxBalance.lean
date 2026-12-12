import LengthGrowth.ActualFlow.FluxPosition
import LengthGrowth.ActualFlow.FluxClock
import LengthGrowth.ActualFlow.FluxSlice
import LengthGrowth.ActualFlow.FluxTime

/-! Propagation of closure at weak regularity on a compact time interval.
The hypotheses involve one-dimensional absolute continuity, the
balance equations almost everywhere and a single integrability condition. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Real

def projectedRate (l d : ℝ → ℝ) (θ h : ℝ → ℝ → ℝ) (t x : ℝ) :=
  fluxDensity (l t) (d t) (θ t x) (h t x) t

structure Balance (T : ℝ) (l d : ℝ → ℝ) (θ h v B F : ℝ → ℝ → ℝ) : Prop where
  length : AbsolutelyContinuousOnInterval l 0 T
  time : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
    AbsolutelyContinuousOnInterval (fun t => θ t x) 0 T ∧
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt l (d t) t ∧
      HasDerivAt (fun r => θ r x) (h t x) t
  space : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    AbsolutelyContinuousOnInterval (θ t) 0 1 ∧
    AbsolutelyContinuousOnInterval (B t) 0 1 ∧
    AbsolutelyContinuousOnInterval (F t) 0 1 ∧
    (∀ᵐ x : ℝ, x ∈ Ioo 0 1 →
      HasDerivAt (θ t) (l t * v t x) x ∧
      HasDerivAt (B t) (l t/2 + d t - l t * v t x * F t x) x ∧
      HasDerivAt (F t) (l t * (v t x * B t x - h t x)) x) ∧
    B t 0 = 0 ∧ B t 1 = 0 ∧ F t 0 = 0 ∧ θ t 1 = 0
  rate : Integrable (Function.uncurry (projectedRate l d θ h))
    ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 1)))

variable {T : ℝ} {l d : ℝ → ℝ} {θ h v B F : ℝ → ℝ → ℝ}

theorem Balance.mean_zero (P : Balance T l d θ h v B F) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ x in (0:ℝ)..1, projectedRate l d θ h t x) = 0 := by
  filter_upwards [P.space] with t ht
  obtain ⟨ha,hb,hf,eq,b₀,b₁,f₀,a₁⟩ := ht
  have e := flux_slice ha hb hf eq b₀ b₁ f₀ a₁
  unfold projectedRate fluxDensity
  rw [intervalIntegral.integral_const_mul,e,mul_zero]

theorem Balance.conserved (P : Balance T l d θ h v B F) (hT : 0 ≤ T)
    (hc : ContinuousOn (θ 0) (uIcc 0 1)) :
    exp (T/2) * (l T * ∫ x in (0:ℝ)..1, cos (θ T x)) =
      l 0 * ∫ x in (0:ℝ)..1, cos (θ 0 x) := by
  let p := fun t x => exp (t/2) * l t * cos (θ t x)
  have hi : IntervalIntegrable (p 0) volume 0 1 :=
    (continuous_cos.comp_continuousOn hc).intervalIntegrable.const_mul _
  have he : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
      p T x - p 0 x = ∫ t in (0:ℝ)..T, projectedRate l d θ h t x := by
    filter_upwards [P.time] with x hx
    exact flux_clock hT P.length hx.1 hx.2
  have e := time_integral hT hi P.rate he
  have hz : (∫ t in (0:ℝ)..T, (∫ x in (0:ℝ)..1, projectedRate l d θ h t x)) = 0 := by
    rw [intervalIntegral.integral_of_le hT]
    exact (integral_congr_ae P.mean_zero).trans (by simp)
  rw [hz,sub_eq_zero] at e
  simpa only [p,intervalIntegral.integral_const_mul,zero_div,exp_zero,one_mul,mul_assoc] using e


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Balance.conserved
