import LengthGrowth.LongChords.SubarcModes

/-! # Continuous spatial tests of an integral remainder -/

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

namespace Average
variable {K B : ℝ} {F G : ℕ → ℝ → ℝ} {φ ψ : ℝ → ℝ}

def pair (φ f : ℝ → ℝ) := ∫ x in (0:ℝ)..1,φ x*f x
def norm₁ (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1,|f x|
theorem norm₁_nonneg (f) : 0≤norm₁ f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
theorem pair_abs (p : Continuous φ) (a : Continuous f) (h : ∀ x∈Icc 0 1, |φ x|≤B) :
    |pair φ f|≤B*norm₁ f := by
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  rw [norm₁,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one ((p.mul a).abs.intervalIntegrable _ _)
    ((continuous_const.mul a.abs).intervalIntegrable _ _)
  intro x i
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (h x i) (abs_nonneg _)

theorem pair_dist (p : Continuous φ) (q : Continuous ψ) (a : Continuous f)
    (h : ∀ x∈Icc 0 1, |φ x-ψ x|≤B) :
    dist (pair φ f) (pair ψ f)≤B*norm₁ f := by
  rw [Real.dist_eq,pair,pair,←intervalIntegral.integral_sub
    (f:=fun x => φ x*f x) (g:=fun x => ψ x*f x)
    ((p.mul a).intervalIntegrable _ _) ((q.mul a).intervalIntegrable _ _)]
  simp only [←sub_mul]
  exact pair_abs (p.sub q) a h

theorem pair_const (r) (f) : pair (fun _ => r) f=r*total f :=
  intervalIntegral.integral_const_mul _ _

theorem poly (p : Polynomial ℝ) : ContDiff ℝ 1 (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q i j => simp only [Polynomial.eval_add];exact i.add j
  | monomial n x =>
    simp only [Polynomial.eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow n)

theorem by_parts (c : ContDiff ℝ 1 φ) (a : Continuous f) :
    pair φ f=φ 1*prim f 1 - pair (deriv φ) (prim f) := by
  have i := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) c.continuous.continuousOn (prim_cont a).continuousOn
    (fun x _ => (c.differentiable (by decide) x).hasDerivAt)
    (fun x _ => prime a x) ((c.continuous_deriv le_rfl).intervalIntegrable _ _)
    (a.intervalIntegrable _ _)
  simpa only [pair,show prim f 0=0 by simp [prim],mul_zero,sub_zero] using i
end Average
end Recovery

end

/-! ## Continuous spatial tests by polynomial approximation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Average
variable {K B : ℝ} {F G : ℕ → ℝ → ℝ} {φ ψ : ℝ → ℝ}

theorem pair_sqz (a : ∀ n,Continuous (F n))
    (k : ∀ n,norm₁ (F n)≤K) {e : ℕ → ℝ} (u : Tendsto e atTop (𝓝 0))
    (h : ∀ n,∀ x∈Icc (0:ℝ) 1,|prim (F n) x|≤e n) (r : Continuous φ) :
    Tendsto (fun n => pair φ (F n)) atTop (𝓝 0) := by
  have p (g : ℝ → ℝ) (b : ContDiff ℝ 1 g) :
      Tendsto (fun n => pair g (F n)) atTop (𝓝 0) := by
    have v : Tendsto (fun n => prim (F n) 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => h n 1 (right_mem_Icc.mpr zero_le_one)) u
    have l : Tendsto (fun n => pair (deriv g) (prim (F n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero (fun _ => abs_nonneg _) _
        (show Tendsto (fun n => e n*norm₁ (deriv g)) atTop (𝓝 0) from by
          simpa only [zero_mul] using u.mul_const (norm₁ (deriv g)))
      intro n
      rw [show pair (deriv g) (prim (F n))=pair (prim (F n)) (deriv g) from
        by simp only [pair,mul_comm]]
      exact pair_abs (prim_cont (a n)) (b.continuous_deriv le_rfl) (h n)
    simp only [by_parts b (a _)]
    simpa only [mul_zero,sub_zero] using (v.const_mul (g 1)).sub l
  have d := (norm₁_nonneg (F 0)).trans (k 0)
  apply Metric.tendsto_nhds.mpr
  intro δ j
  let η := δ/(2*(K+1))
  have o : 0<η := by unfold η;positivity
  obtain ⟨g,t⟩ := exists_polynomial_near_of_continuousOn 0 1 φ r.continuousOn η o
  filter_upwards [Metric.tendsto_nhds.mp (p _ (poly g)) _ (half_pos j)] with n b
  have w := pair_dist r g.continuous (a n) (B:=η)
    (fun x i => by rw [abs_sub_comm];exact (t x i).le)
  apply (dist_triangle _ _ _).trans_lt
  have m := mul_le_mul_of_nonneg_left (k n) o.le
  have e : η*(2*(K+1))=δ := div_mul_cancel₀ _ (by positivity)
  exact add_lt_add_of_le_of_lt (w.trans (m.trans (by linarith only [e,o] : η*K≤δ/2))) b |>.trans_eq
    (add_halves δ)
end Average
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Average.norm₁_nonneg
#print axioms LengthGrowth.LongChords.Recovery.Average.pair_abs
#print axioms LengthGrowth.LongChords.Recovery.Average.pair_dist
#print axioms LengthGrowth.LongChords.Recovery.Average.pair_const
#print axioms LengthGrowth.LongChords.Recovery.Average.poly
#print axioms LengthGrowth.LongChords.Recovery.Average.by_parts
#print axioms LengthGrowth.LongChords.Recovery.Average.pair_sqz
