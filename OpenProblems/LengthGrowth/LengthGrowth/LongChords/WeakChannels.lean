import LengthGrowth.LongChords.SquareTests

/-! # Weak flow estimates on each compact time interval -/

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

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

def flowTest (m : ℝ) (L₁ : Field → ℝ) (Z R φ : ℝ → ℝ) :=
  flux L₁ (fun x => φ x*Z x)/m+pair φ R

theorem flow_bound (i : Positive B L₁) (b : 0≤B) (p : 0<m) (k : 1/m≤K)
    (y : Phase.Sq 1 Z) (u : rms 1 Z≤C) (v : Phase.Sq 1 R) (z : rms 1 R≤D) :
    DualBound 1 (4*B*C*K+D) (flowTest m L₁ Z R) := by
  have r := (one_div_pos.mpr p).le.trans k
  have w := (rms_nonneg _ _).trans u
  have a := (rms_nonneg _ _).trans z
  refine ⟨by positivity,?_,?_⟩
  · intro f h
    rw [flowTest,add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_div,abs_of_pos p,div_eq_mul_one_div]
      have o := (flux_bound i b (h.prod y)).trans
        (mul_le_mul_of_nonneg_left ((rms_product zero_lt_one h y).trans
          (mul_le_mul_of_nonneg_left u (rms_nonneg _ _))) (by positivity))
      apply (mul_le_mul o k (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (rms_nonneg _ _) w))).trans
      exact le_of_eq (by ring)
    rw [mul_comm]
    exact (rms_pair zero_lt_one h v).trans (mul_le_mul_of_nonneg_left z (rms_nonneg _ _))
  intro f g h l
  have e : (fun x => (f x-g x)*Z x)=fun x => f x*Z x-g x*Z x := by funext x;ring
  have q : pair f R-pair g R=pair (fun x => f x-g x) R := first_change h l v
  rw [flowTest,flowTest,flowTest,e,flux_sub i (h.prod y) (l.prod y),←q,sub_div]
  ring

theorem charge_rate (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : Continuous φ) (l : Periodic φ) (j : t∈Icc (0:ℝ) 1) :
    flowTest (m₁ t) (ν t) (densityAt m₁ Y₁ Y₂ t) (current m₁ τ Y₁ Y₂ t) φ=
      weightedRate φ m₁ τ ν Y₁ Y₂ t := by
  have p := mass_limit_pos v₁ j
  have h := bounded_int (fine_meas i _ _ _) (fine_bound ((route v₁ d).slice t) i l 0)
  have e : (fun x => φ x*densityAt m₁ Y₁ Y₂ t x)=
      fun x => √(m₁ t)*fine 0 φ (lift Y₁ t) (lift Y₂ t) x := by
    funext x
    exact mul_left_comm _ _ _
  rw [flowTest,weightedRate,e,flux_mul (d.positive t) h]
  congr 1
  field_simp
  rw [Real.sq_sqrt p.le,mul_comm]

end Balance
end Material
end Recovery

end

/-! ## Differentiating identities valid on every compact subinterval -/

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

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

def SegmentLaw (I₀ : Set ℝ) (f g : ℝ → ℝ) :=
  ∀ a∈I₀,∀ b∈I₀,a≤b → IntervalIntegrable g volume a b ∧ f b-f a=∫ t in a..b,g t

theorem rational_cover (o : IsOpen I₀) (i : t∈I₀) :
    ∃ a b : ℚ,(a:ℝ)∈I₀ ∧ (b:ℝ)∈I₀ ∧ t∈Ioo (a:ℝ) b := by
  obtain ⟨u,v,h,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds i)
  obtain ⟨a,x,y⟩ := exists_rat_btwn h.1
  obtain ⟨b,z,w⟩ := exists_rat_btwn h.2
  exact ⟨a,b,k ⟨x,y.trans h.2⟩,k ⟨h.1.trans z,w⟩,y,z⟩

theorem SegmentLaw.deriv (r : SegmentLaw I₀ f g) (o : IsOpen I₀) :
    ∀ᵐ t,t∈I₀ → HasDerivAt f (g t) t := by
  have e (a b : ℚ) :
      ∀ᵐ t : ℝ,(a:ℝ)∈I₀ → (b:ℝ)∈I₀ → t∈I₀ → t∈Ioo (a:ℝ) b → HasDerivAt f (g t) t := by
    by_cases u : (a:ℝ)∈I₀ ∧ (b:ℝ)∈I₀ ∧ (a:ℝ)≤(b:ℝ)
    · have h := (r _ u.1 _ u.2.1 u.2.2).1
      filter_upwards [h.ae_hasDerivAt_integral] with t w
      intro _ _ k j
      have y := (w (Icc_subset_uIcc (Ioo_subset_Icc_self j)) (a:ℝ) left_mem_uIcc).add_const (f a)
      apply y.congr_of_eventuallyEq
      filter_upwards [o.mem_nhds k,lt_mem_nhds j.1] with x h l
      exact sub_eq_iff_eq_add.mp (r _ u.1 _ h l.le).2
    exact Eventually.of_forall fun _ i j _ k => (u ⟨i,j,k.1.le.trans k.2.le⟩).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (e a)] with t l
  intro i
  obtain ⟨a,b,h,k,z⟩ := rational_cover o i
  exact l a b h k i z

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flow_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.charge_rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rational_cover
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.SegmentLaw.deriv
