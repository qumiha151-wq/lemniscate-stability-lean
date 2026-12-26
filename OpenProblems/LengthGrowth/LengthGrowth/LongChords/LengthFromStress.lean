import LengthGrowth.LongChords.OscillatorLength

/-! # Uniform convergence of physical length from the oscillator and planar estimates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Planar
open Phase Phase.Time
variable {w z r l₁ : ℝ → ℝ} {x₁ x₂ y₁ y₂ m n : ℝ}
namespace RecoveryLimit
open Evolution.Sequence
variable {a b C c β : ℝ} {K : Set ℝ} {D E M L : ℕ → ℝ → ℝ}
variable {e : ℕ → ℝ} {m₁ M₀ : ℝ → ℝ} {F U J G W H A B : ℕ → ℝ → ℝ → ℝ}
variable {X Y P Q R S : ℝ → ℝ → ℝ}
variable (w₁ : Pair a b C e E D m₁ F U J G W H X Y P Q)
include w₁

theorem Pair.oscillation_error (v : IsCompact K) (h : K ⊆ Ioo a b)
    (w : ∀ n,∀ t∈K, ∃ z : Oscillation.Wave (L n t) (e n) C β (J n t) (H n t),
      (∫ x in 0..L n t,z.F x^2)=D n t) :
    TendstoUniformlyOn (fun n t => β*L n t-total (rad (J n t) (H n t)))
      (fun _ => 0) atTop K := by
  have r : TendstoUniformlyOn (fun n t => e n^2*D n t) (fun _ => 0) atTop K := by
    apply compact_uniform v
    intro s i p k n u
    exact (w₁.one.reindex u).toRegime.last (h i) k
  apply zero_iff.mpr
  intro d o
  have z := zero_lt_one.trans_le (w₁.one.cost 0).bound
  have y : ContinuousAt (fun x : ℝ => C^5*√(C*x)) 0 := by fun_prop
  obtain ⟨δ,k,m⟩ := Metric.continuousAt_iff.mp y _ (half_pos o)
  have l : Tendsto (fun n => C^3*e n^2) atTop (𝓝 0) := by
    simpa using (w₁.one.high.pow 2).const_mul (C^3)
  filter_upwards [zero_iff.mp r _ k,l.eventually (gt_mem_nhds (half_pos o))]
    with n i j
  intro t u
  obtain ⟨y',a₁⟩ := w n t u
  have m₁ := m (x:=e n^2*D n t) (by rw [Real.dist_eq,sub_zero];exact i t u)
  rw [Real.dist_eq,mul_zero,Real.sqrt_zero,mul_zero,sub_zero,
    abs_of_nonneg (by positivity)] at m₁
  exact (y'.length_estimate a₁).trans_lt (by linarith only [m₁,j])

theorem Pair.original_length (v : IsCompact K) (h : K ⊆ Ioo a b) (k : 0<β)
    (w : ∀ n,∀ t∈K, ∃ z : Oscillation.Wave (L n t) (e n) C β (J n t) (H n t),
      (∫ x in 0..L n t,z.F x^2)=D n t) :
    TendstoUniformlyOn L (fun t => total (rad (P t) (Q t))/β) atTop K := by
  have u := sum_zero (w₁.oscillation_error v h w) (w₁.coarse_length v h)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro d e
  filter_upwards [zero_iff.mp u _ (mul_pos e k)] with n g
  intro t i
  rw [Real.dist_eq,abs_sub_comm,sub_div' k.ne',abs_div,abs_of_pos k,div_lt_iff₀ k]
  simpa only [sub_add_sub_cancel,mul_comm β] using g t i

end RecoveryLimit
end Planar
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Planar.RecoveryLimit.Pair.original_length
