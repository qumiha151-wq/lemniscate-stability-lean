import LengthGrowth.LongChords.PhasePotential

/-! # Quadratic norm bounds on spatial tests -/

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

def rms (P : ℝ) (f : ℝ → ℝ) := √(Phase.normSq P f)

theorem rms_nonneg (P f) : 0≤rms P f := Real.sqrt_nonneg _

theorem rms_sq (p : 0<P) (f) : rms P f^2=Phase.normSq P f :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg p.le fun _ _ => sq_nonneg _)

theorem pair_inner (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g) :
    Phase.pair P f g=inner ℝ (Phase.Time.embed P f) (Phase.Time.embed P g) := by
  rw [Phase.pair,intervalIntegral.integral_of_le p.le,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Phase.Time.coe_embed i,Phase.Time.coe_embed j] with t a b
  rw [a,b,Real.inner_apply,mul_comm]

theorem norm_embed (p : 0<P) (i : Phase.Sq P f) :
    ‖Phase.Time.embed P f‖=rms P f := by
  rw [rms,show Phase.normSq P f=Phase.pair P f f by simp only [Phase.normSq,Phase.pair,pow_two],
    pair_inner p i i,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem rms_pair (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g) :
    |Phase.pair P f g|≤rms P f*rms P g := by
  rw [pair_inner p i j,←norm_embed p i,←norm_embed p j]
  exact abs_real_inner_le_norm _ _

theorem sq_abs' (i : Phase.Sq P f) : Phase.Sq P (fun x => |f x|) :=
  ⟨i.1.abs,by simpa only [sq_abs] using! i.2⟩

theorem rms_abs (P f) : rms P (fun x => |f x|)=rms P f := by
  simp only [rms,Phase.normSq,sq_abs]

theorem rms_product (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g) :
    (∫ x in 0..P,|f x*g x|)≤rms P f*rms P g := by
  have e := rms_pair p (sq_abs' i) (sq_abs' j)
  rw [rms_abs,rms_abs] at e
  simp only [abs_mul]
  exact (le_abs_self _).trans e

theorem sq_sub (i : Phase.Sq P f) (j : Phase.Sq P g) : Phase.Sq P (fun x => f x-g x) := by
  refine ⟨i.1.sub j.1,?_⟩
  simp only [sub_sq,mul_assoc]
  exact (i.2.sub ((i.prod j).const_mul _)).add j.2

theorem sq_add (i : Phase.Sq P f) (j : Phase.Sq P g) : Phase.Sq P (fun x => f x+g x) := by
  refine ⟨i.1.add j.1,?_⟩
  simp only [add_sq,mul_assoc]
  exact (i.2.add ((i.prod j).const_mul _)).add j.2

theorem sq_ct (i : Continuous f) (j : Phase.Sq P g) : Phase.Sq P (fun x => f x*g x) := by
  refine ⟨j.1.continuousOn_mul i.continuousOn,?_⟩
  simp only [mul_pow]
  exact j.2.continuousOn_mul (i.pow 2).continuousOn

theorem rms_sub (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g) :
    rms P (fun x => f x-g x)=dist (Phase.Time.embed P f) (Phase.Time.embed P g) := by
  change √(Phase.Time.gap P f g)=_
  rw [←Phase.Time.metric_gap p i j,Real.sqrt_sq dist_nonneg]

theorem rms_le_bound (p : 0<P) (i : Phase.Sq P f) (j : ∀ x∈Icc 0 P,|f x|≤D) :
    rms P f≤√P*D := by
  have h : 0≤D := (abs_nonneg _).trans (j 0 (left_mem_Icc.mpr p.le))
  rw [rms,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt p.le]
  refine ⟨by positivity,?_⟩
  have z : (∫ _ in (0:ℝ)..P,D^2)=P*D^2 := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [←z]
  apply intervalIntegral.integral_mono_on p.le i.2 intervalIntegrable_const
  intro x t
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (j x t) _

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_product
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sq_sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sq_add
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sq_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_le_bound
