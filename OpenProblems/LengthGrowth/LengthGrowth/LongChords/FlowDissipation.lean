import LengthGrowth.LongChords.WindingPeriod
import LengthGrowth.ActualFlow.ActualForceDissipation

/-! # The annular dissipation rate for actual normal flows -/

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

theorem stress_identity (r : ∀ x,deriv γ x≠0) (x) :
    ‖stress γ x‖^2=(curvature γ x^2/2)^2+curvatureGradient γ x^2 := by
  have t : ‖tangent γ x‖=1 := by
    rw [tangent,arcDerivative,norm_smul,ActualFlow.speed,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (r x))]
  rw [stress,normal,←mul_assoc,←add_mul,norm_mul,t,mul_one,Complex.sq_norm]
  rw [show (curvature γ x:ℂ)^2/2=↑(curvature γ x^2/2:ℝ) by push_cast;rfl]
  simp [Complex.normSq_apply,pow_two]

theorem sup_bound (r : ∀ x,deriv γ x≠0) (v : ‖stress γ x‖≤R₀) :
    |curvature γ x|≤√(2*R₀) ∧ |curvatureGradient γ x|≤R₀ := by
  have i := pow_le_pow_left₀ (norm_nonneg _) v 2
  rw [stress_identity r] at i
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have j : curvature γ x^2/2≤R₀ := by
      apply le_of_sq_le_sq _ ((norm_nonneg _).trans v)
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) i
    linarith only [j]
  · apply le_of_sq_le_sq _ ((norm_nonneg _).trans v)
    rw [sq_abs]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) i

end Material
end Recovery

end

/-! ## Relative growth of the physical dissipation in the one-scale annulus -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

def cap (z₁ : ForwardImmersion) (t R₀ : ℝ) :=
  ∀ x∈Icc 0 z₁.period,‖stress (z₁.position t) x‖≤R₀

def scaledE (z₁ : ForwardImmersion) (K t : ℝ) := z₁.energy t/K^3
def scaledD (z₁ : ForwardImmersion) (K t : ℝ) := z₁.dissipation t/K^3
def scale (K : ℝ) := 1/K^2

theorem rate (p : z₁.IsNormalFEF) (k : 0<t) (h : cap z₁ t R₀) :
    deriv z₁.dissipation t≤152*R₀^2*z₁.dissipation t := by
  let r := z₁.regularPositionAt k.le
  have v := force_rate_spatial (γ:=z₁.position t) (M:=√(2*R₀)) (S:=R₀) z₁.period_pos.le r.smooth r.regular r.periodic
    (fun x i => (sup_bound r.regular (h x i)).1) (fun x i => (sup_bound r.regular (h x i)).2)
  have u := (z₁.interior.force_dissipation_variation (z₁.interior_isNormalFEF p) k).deriv
  have q : deriv z₁.dissipation t+z₁.forceSecondMass t ≤
      (36*√(2*R₀)^4+8*R₀^2)*z₁.dissipation t := by
    change deriv z₁.interior.dissipation t+_≤_
    rw [u]
    exact v
  have n : 0≤z₁.forceSecondMass t :=
    intervalIntegral.integral_nonneg_of_forall z₁.period_pos.le
      (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have a : 0≤R₀ := (norm_nonneg _).trans (h _ (left_mem_Icc.mpr z₁.period_pos.le))
  rw [show √(2*R₀)^4=(2*R₀)^2 by rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]] at q
  linarith only [n,q]

theorem dE (p : z₁.IsNormalFEF) (k : 0<t) (K) :
    HasDerivAt (scaledE z₁ K) (-scaledD z₁ K t) t := by
  unfold scaledD
  rw [←neg_div]
  exact (z₁.energy_hasDerivAt_normal p k).div_const (K^3)

theorem growth (p : z₁.IsNormalFEF) (k : 0<t) (r : 0<K) (h : cap z₁ t (M*K^2)) :
    scale K^2*deriv (scaledD z₁ K) t≤152*M^2*scaledD z₁ K t := by
  have i : deriv (scaledD z₁ K) t=deriv z₁.dissipation t/K^3 :=
    ((z₁.dissipation_differentiable_positive k).hasDerivAt.div_const _).deriv
  rw [i,scale,scaledD]
  field_simp
  exact (rate p k h).trans_eq (by ring)

end Material
end Recovery

end

/-! ## The energy and the loss of a rescaled physical flow -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

open Phase.Transport

theorem actual_cost (h : z₁.IsNormalFEF) (i : 0<a) (r : 0<K) (v : 1≤C)
    (k : 152*M^2≤C) (l : ∀ t∈Icc a b,cap z₁ t (M*K^2)) :
    Cost a b (scale K) C (scaledE z₁ K) (scaledD z₁ K) := by
  have p (t) (s : t∈Icc a b) := i.trans_le s.1
  refine ⟨by unfold scale;positivity,v,fun t _ =>
    div_nonneg (z₁.dissipation_nonneg t) (by positivity),
    fun t j => dE h (p t j) K,
    fun t j => (z₁.dissipation_differentiable_positive (p t j)).div_const _,?_⟩
  intro t j
  exact (growth h (p t j) r (l t j)).trans (mul_le_mul_of_nonneg_right k
    (div_nonneg (z₁.dissipation_nonneg t) (by positivity)))

theorem falling (h : z₁.IsNormalFEF) (i : 0<a) (j : a≤b) (r : 0<K) :
    Falling a b (scaledE z₁ K) := by
  have k (t) (u : t∈Icc a b) := dE h (i.trans_le u.1) K
  have c : ContinuousOn (scaledD z₁ K) (Icc a b) :=
    (z₁.dissipation_continuousOn.mono (fun _ u => i.le.trans u.1)).div_const _
  obtain ⟨M,l⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  have y : LipschitzOnWith M.toNNReal (scaledE z₁ K) (Icc a b) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun t v => (k t v).differentiableAt) ?_ (convex_Icc a b)
    intro t v
    rw [(k t v).deriv,nnnorm_neg,←NNReal.coe_le_coe,coe_nnnorm]
    exact (l _ v).trans (Real.le_coe_toNNReal _)
  refine ⟨LipschitzOnWith.absolutelyContinuousOnInterval
    (by rwa [uIcc_of_le j] : LipschitzOnWith M.toNNReal (scaledE z₁ K) (uIcc a b)),?_⟩
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) y.continuousOn
    (fun x v => (k x (interior_subset v)).hasDerivWithinAt)
    (fun x _ => neg_nonpos.mpr (div_nonneg (z₁.dissipation_nonneg x) (by positivity)))

theorem physical_loss (h : z₁.IsNormalFEF) (i : 0<a) (j : a≤b) (K : ℝ) (f : ℝ → ℝ) :
    loss a b (scaledE z₁ K) f=(∫ t in a..b,f t*scaledD z₁ K t) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le j]
  intro t v
  simp only [(dE h (i.trans_le v.1) K).deriv,neg_neg]

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.stress_identity
#print axioms LengthGrowth.LongChords.Recovery.Material.sup_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.rate
#print axioms LengthGrowth.LongChords.Recovery.Material.growth
#print axioms LengthGrowth.LongChords.Recovery.Material.actual_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.falling
#print axioms LengthGrowth.LongChords.Recovery.Material.physical_loss
