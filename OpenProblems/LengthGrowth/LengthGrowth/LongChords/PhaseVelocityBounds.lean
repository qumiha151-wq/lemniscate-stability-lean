import LengthGrowth.LongChords.WeakNorm

/-! # Bounds for the phase density and the additional current -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

theorem rms_add (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g) :
    rms P (fun x => f x+g x)≤rms P f+rms P g := by
  rw [←norm_embed p i,←norm_embed p j,←norm_embed p (sq_add i j)]
  have e : Phase.Time.embed P (fun x => f x+g x)=Phase.Time.embed P f+Phase.Time.embed P g := by
    apply Lp.ext
    filter_upwards [Phase.Time.coe_embed (sq_add i j),Phase.Time.coe_embed i,
      Phase.Time.coe_embed j,Lp.coeFn_add (Phase.Time.embed P f) (Phase.Time.embed P g)] with t a b c d
    rw [a,d,Pi.add_apply,b,c]
  rw [e]
  exact norm_add_le _ _

theorem rms_mul (p : 0<P) (i : Continuous f) (j : Phase.Sq P g)
    (h : ∀ x∈Icc 0 P,|f x|≤D) :
    rms P (fun x => f x*g x)≤D*rms P g := by
  have d : 0≤D := (abs_nonneg _).trans (h 0 (left_mem_Icc.mpr p.le))
  rw [rms,Real.sqrt_le_iff,mul_pow,rms_sq p]
  refine ⟨mul_nonneg d (rms_nonneg _ _),?_⟩
  rw [Phase.normSq,Phase.normSq,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on p.le (sq_ct i j).2 (j.2.const_mul _)
  intro x t
  rw [mul_pow,←sq_abs (f x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h x t) _) (sq_nonneg _)

theorem root_component (p : 0<s) (l : s^4=a^2+b^2) (j : s^2≤2*K) :
    |a/(2*s)|≤√(2*K) := by
  have h : |a|≤s^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [sq_abs,←pow_mul,show 2*2=4 by decide,l]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [abs_div,abs_of_pos (mul_pos two_pos p)]
  exact (div_le_iff₀ (mul_pos two_pos p)).mpr (h.trans (by
    have e := Real.le_sqrt_of_sq_le j
    nlinarith only [mul_le_mul_of_nonneg_right e p.le,sq_nonneg s]))

theorem phaseFlux_bound (d : Moving C K m α R₀ W₁ W₂ X V L₁)
    (a : Phase.Sq 1 R) (b : Phase.Sq 1 Z) :
    Phase.Sq 1 (phaseFlux R₀ W₁ W₂ R Z) ∧
    rms 1 (phaseFlux R₀ W₁ W₂ R Z)≤√(2*K)*(rms 1 R+rms 1 Z) := by
  let f := fun x => W₁ x/(2*R₀ x)
  let g := fun x => W₂ x/(2*R₀ x)
  have q := d.local_loss.data
  have i : Continuous f := q.one.div (continuous_const.mul q.root)
    fun x => (mul_pos two_pos (q.pos x)).ne'
  have j : Continuous g := q.two.div (continuous_const.mul q.root)
    fun x => (mul_pos two_pos (q.pos x)).ne'
  have e : phaseFlux R₀ W₁ W₂ R Z=fun x => f x*R x+g x*Z x := by
    funext x
    simp only [phaseFlux,f,g,add_div,div_mul_eq_mul_div]
  have h := stress_norm d.local_loss.root_eq
  rw [e,mul_add]
  refine ⟨sq_add (sq_ct i a) (sq_ct j b),(rms_add zero_lt_one (sq_ct i a) (sq_ct j b)).trans ?_⟩
  exact add_le_add (rms_mul zero_lt_one i a fun x _ =>
    root_component (q.pos x) (h x) (d.band.range x).2) (rms_mul zero_lt_one j b fun x _ =>
      root_component (q.pos x) ((h x).trans (add_comm _ _)) (d.band.range x).2)

end Balance
end Material
end Recovery

end

/-! ## Uniform bounds for the phase transport equation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

def currentBound (K B : ℝ) := √(2*K)*(√(B*forcePrice K B)+√(B*forcePrice K B))

theorem current_bound (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,Phase.Sq 1 (current m₁ τ Y₁ Y₂ t) ∧
      rms 1 (current m₁ τ Y₁ Y₂ t)≤currentBound (bound c M) (T+M^2) := by
  have r := route v₁ d
  filter_upwards [r.one.rows,r.two.rows,regular_slices v₁ d,current_stop v₁] with t a b e u
  by_cases h : 0<deriv τ t
  · obtain ⟨j,w⟩ := phaseFlux_bound (e h) a.rate.1 b.rate.1
    exact ⟨j,w.trans (mul_le_mul_of_nonneg_left
      (add_le_add (Real.sqrt_le_sqrt a.rate.2) (Real.sqrt_le_sqrt b.rate.2)) (Real.sqrt_nonneg _))⟩
  rw [u h]
  refine ⟨Phase.Sq.of_cont continuousOn_const,?_⟩
  simp only [rms,Phase.normSq,Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),
    intervalIntegral.integral_zero,Real.sqrt_zero]
  unfold currentBound
  positivity

def densityBound (M C : ℝ) := √(M^2)*roof C 0

theorem density_bound (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : t∈Icc 0 1) (x) :
    densityAt m₁ Y₁ Y₂ t x∈Icc 0 (densityBound M C) := by
  have g := (route v₁ d).slice t
  have y : m₁ t≤M^2 := le_of_tendsto (v₁.clock.energy.tendsto_at i)
    (Eventually.of_forall fun n => (le_abs_self _).trans ((ps n).mass_bound i))
  have u := shell_nonneg 0 (deriv (lift Y₁ t) x) (deriv (lift Y₂ t) x)
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) u,mul_le_mul (Real.sqrt_le_sqrt y) ?_ u (Real.sqrt_nonneg _)⟩
  apply shell_cap
  · simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (c_nonneg v₁.one)] using
      norm_deriv_le_of_lipschitz (x₀:=x) g.one
  simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (c_nonneg v₁.one)] using
    norm_deriv_le_of_lipschitz (x₀:=x) g.two

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_add
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.root_component
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.phaseFlux_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.current_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.density_bound
