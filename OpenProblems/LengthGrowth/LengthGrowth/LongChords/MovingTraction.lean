import LengthGrowth.LongChords.CenteredTransport

/-! # The derivative of stress against a moving continuous test -/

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
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Dissipation
variable {W₁ W₂ R₀ : ℝ → ℝ} {e₂ m₂ : ℕ → ℝ} {w z₀ : ∀ n,Axis c K (e₂ n) (m₂ n)}
  {F : ℕ → ℝ → ℝ}

theorem slice_regular (p : Paired w z₀ m R₀ W₁ W₂) (d : ∀ n,(w n).cost≤D) :
    Phase.AC2 1 W₁ ∧ Phase.AC2 1 W₂ := by
  have g : 0<m := by
    have r : 1≤K*m := by
      apply ge_of_tendsto' (p.sample.mass.const_mul K)
      intro n
      exact (div_le_iff₀ (w n).mass).mp (w n).lower
    exact pos_of_mul_pos_right (zero_lt_one.trans_le r) (zero_le_one.trans (w 0).large)
  apply Gradient.regularity ⟨g,p.one.lim,p.two.lim,p.sample.root.lim,p.sample.positive⟩
    zero_lt_one (L₁:=fun a => ‖a‖*D)
  intro f g q a b l r
  rw [one_mul]
  apply le_of_tendsto' (p.dual a b l)
  intro n
  let i := w n
  apply (dual_bound _ _ a.continuous b.continuous l.continuous r).trans
  refine le_trans (le_trans (le_abs_self _) (pair_abs l.continuous i.continuous_cost
    (B:=‖field q‖) ?_)) ?_
  · intro x y
    simpa only [field_eq l.continuous.continuousOn,Real.norm_eq_abs] using
      (field q).norm_coe_le_norm (⟨x,y⟩ : Icc (0:ℝ) 1)
  have e : norm₁ (fun x => i.g x*i.f x^2)=i.cost := by
    apply intervalIntegral.integral_congr
    intro x _
    exact abs_of_nonneg (mul_nonneg (i.pg' x).le (sq_nonneg _))
  rw [e]
  exact mul_le_mul_of_nonneg_left (d n) (norm_nonneg _)

def traction (a : Axis c K ε m) (x) := a.g x*a.f x*a.N x

theorem traction_ct (a : Axis c K ε m) : Continuous (traction a) := (a.cg.mul a.df.continuous).mul a.cn

theorem traction_size (a : Axis c K ε m) : norm₁ (traction a)≤K+a.cost := by
  have e : Continuous (fun x => a.g x+a.g x*a.f x^2) := a.cg.add a.continuous_cost
  refine (total_mon (traction_ct a).abs e ?_).trans ?_
  · intro x
    rw [traction,abs_mul,abs_mul,abs_of_pos (a.pg' x),mul_assoc]
    have u : |a.f x| * |a.N x|≤1+a.f x^2 := by
      apply (mul_le_of_le_one_right (abs_nonneg _) (a.boundN x)).trans
      nlinarith [sq_abs (a.f x),sq_nonneg (|a.f x|-1/2)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left u (a.pg' x).le
  unfold total
  rw [intervalIntegral.integral_add (a.cg.intervalIntegrable _ _) (a.continuous_cost.intervalIntegrable _ _)]
  exact add_le_add_left a.length _
end Equation
end Material
end Recovery

end

/-! ## Convergence of the derivative work with moving continuous tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Dissipation
variable {W₁ W₂ R₀ : ℝ → ℝ} {e₂ m₂ : ℕ → ℝ} {w z₀ : ∀ n,Axis c K (e₂ n) (m₂ n)}
  {F : ℕ → ℝ → ℝ}

theorem derivative_dist (p : Continuous φ) (q : Continuous ψ)
    (a : IntervalIntegrable f volume 0 1)
    (h : ∀ x∈Icc 0 1, |φ x-ψ x|≤B) :
    dist (pair φ f) (pair ψ f)≤B*norm₁ f := by
  have e : IntervalIntegrable (fun x => φ x*f x) volume 0 1 := a.continuousOn_mul p.continuousOn
  have i : IntervalIntegrable (fun x => ψ x*f x) volume 0 1 := a.continuousOn_mul q.continuousOn
  rw [Real.dist_eq,pair,pair,←intervalIntegral.integral_sub e i]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  rw [norm₁,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (e.sub i).abs (a.abs.const_mul _)
  intro x j
  rw [←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (h x j) (abs_nonneg _)

theorem moving_pair {G : ℕ → ℝ → ℝ} (a : Slow F f)
    (b : ∀ n,Continuous (G n)) (i : IntervalIntegrable g volume 0 1)
    (d : ∀ n,norm₁ (G n)≤D)
    (t : ∀ ψ,ContDiff ℝ 1 ψ → Tendsto (fun n => pair ψ (G n)) atTop (𝓝 (pair ψ g))) :
    Tendsto (fun n => pair (F n) (G n)) atTop (𝓝 (pair f g)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε l
  have u := (norm₁_nonneg _).trans (d 0)
  have v := norm₁_nonneg g
  let δ := ε/(2*D+norm₁ g+1)
  have e : 0<δ := div_pos l (by positivity)
  obtain ⟨p,h⟩ := exists_polynomial_near_of_continuousOn 0 1 f a.lim.continuousOn _ e
  let ψ (x) := p.eval x
  have q : ContDiff ℝ 1 ψ := poly p
  have r := derivative_dist q.continuous a.lim i (B:=δ) (fun x j => (h x j).le)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a.uniform δ e,
    Metric.tendsto_nhds.mp (t _ q) δ e] with n y k
  have m := pair_dist (a.ct n) q.continuous (b n) (B:=2*δ) (by
    intro x j
    have p := y x j
    rw [Real.dist_eq,abs_sub_comm] at p
    exact (abs_sub_le _ (f x) _).trans (by rw [abs_sub_comm (f x)];linarith only [p,h x j]))
  have o := m.trans (mul_le_mul_of_nonneg_left (d n) (by positivity))
  apply (dist_triangle4 _ (pair ψ (G n)) (pair ψ g) _).trans_lt
  have z : δ*(2*D+norm₁ g+1)=ε := div_mul_cancel₀ _ (by positivity)
  linarith only [z,k,r,o]

theorem traction_limit (p : Slow (fun n => (w n).raw) W₁) (h : Phase.AC2 1 W₁)
    (d : ∀ n,(w n).cost≤D) (j : Slow F f) :
    Tendsto (fun n => pair (F n) (traction (w n))) atTop (𝓝 (pair f (deriv W₁))) := by
  apply moving_pair j (fun n => traction_ct (w n)) h.sq.1
    (fun n => (traction_size (w n)).trans (add_le_add_right (d n) _))
  intro ψ b
  rw [←Gradient.parts h b]
  exact derivative_limit p b
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.slice_regular
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.traction_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.traction_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.derivative_dist
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.moving_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.traction_limit
