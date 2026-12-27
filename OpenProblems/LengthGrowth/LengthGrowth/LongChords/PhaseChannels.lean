import LengthGrowth.LongChords.WeakChannels

/-! # Simultaneous derivatives of the position and phase potential -/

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

structure Channel (T D : ℝ) (τ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
    (W : ℝ → (ℝ → ℝ) → ℝ) : Prop where
  domain : Phase.Transport.Scale T τ
  pos : 0≤D
  space : ∀ t,Continuous (Y t)
  control : ∀ᵐ t ∂clockVol,DualBound 1 D (W t)
  law : ∀ φ,ContDiff ℝ 1 φ → Periodic φ →
    SegmentLaw (inside T τ) (fun s => pair φ (Y s)) (fun s => W s φ)

theorem Channel.pair_bound (d : Channel T D τ Y W) (j : ContDiff ℝ 1 φ) (l : Periodic φ)
    (u : s∈inside T τ) (v : t∈inside T τ) (k : s≤t) :
    |pair φ (Y t)-pair φ (Y s)|≤D*|t-s| *rms 1 φ := by
  have e := (d.law _ j l s u t v k).2
  rw [e,mul_right_comm,←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp d.control] with x h i
  rw [Real.norm_eq_abs]
  exact (h (within_unit u.1 v.1 i)).2.1 _ (ct_sq j.continuous)

theorem Channel.lip (d : Channel T D τ Y W) (u : s∈inside T τ) (v : t∈inside T τ) :
    rms 1 (fun x => Y t x-Y s x)≤D*|t-s| := by
  have a := ct_sq (d.space t)
  have b := ct_sq (d.space s)
  obtain ⟨_,y⟩ := dense_unit
  apply rms_dual zero_lt_one y (sq_sub a b) (mul_nonneg d.pos (abs_nonneg _))
  intro n
  obtain ⟨j,l⟩ := y.1 n
  rw [←Phase.pair_change (ct_sq j.continuous) a b]
  rcases le_total s t with k|k
  · exact d.pair_bound j l u v k
  rw [abs_sub_comm,abs_sub_comm t s]
  exact d.pair_bound j l v u k

theorem Channel.read (d : Channel T D τ Y W) :
    ∀ᵐ s ∂clockVol,s∈inside T τ → Reads 1 Y s (W s) := by
  obtain ⟨_,y⟩ := dense_unit
  have i := inside_open d.domain
  have g := ae_all_iff.mpr fun n => (d.law _ (y.1 n).1 (y.1 n).2).deriv i
  filter_upwards [ae_restrict_of_ae g,d.control] with s b e
  intro k
  apply read_dense zero_lt_one y (ct_sq (d.space s)) (Eventually.of_forall fun t => ct_sq (d.space t))
    d.pos _ e (fun n => b n k)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (i.mem_nhds k)] with t j
  exact d.lip k j

end Balance
end Material
end Recovery

end

/-! ## Realizing the position and phase channels from the flow -/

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

def pushed (m₁ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (F U : ℝ → ℝ → ℝ) (t) :=
  flowTest (m₁ t) (ν t) (F t) (U t)

def spatial (Y : ℝ → ℝ → ℝ) (t) := deriv (Y t)
def positionCap (C K B : ℝ) := 4*B*C*K+√(B*forcePrice K B)
def potentialCap (C M K B : ℝ) := 4*B*densityBound M C*K+currentBound K B

theorem position_channel (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (j : Trace C (bound c M) (T+M^2) m₁ ν Y U) :
    Channel T (positionCap C (bound c M) (T+M^2)) τ Y (pushed m₁ ν (spatial Y) U) := by
  have z := c_nonneg v₁.one
  have k := (frameAt u₁ first 0 0 (left_mem_Icc.mpr zero_le_one)).large
  have y := (ps 0).span_pos.le.trans (ps 0).span_up
  refine ⟨v₁.clock.scale,by unfold positionCap;positivity,fun t => (j.space t).continuous,?_,?_⟩
  · filter_upwards [j.rows] with t r
    have e : Phase.Sq 1 (deriv (Y t)) := by
      have b : ∀ x,|deriv (Y t) x|≤C := fun x => by
        simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ z] using
          norm_deriv_le_of_lipschitz (x₀:=x) r.lip
      refine ⟨bounded_int (measurable_deriv _) b,bounded_int ((measurable_deriv _).pow_const 2)
        (K:=C^2) ?_⟩
      intro x
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (b x) 2
    have c₀ : rms 1 (deriv (Y t))≤C := by
      have b := rms_le_bound zero_lt_one e (D:=C) (fun x _ => by
        simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ z] using
          norm_deriv_le_of_lipschitz (x₀:=x) r.lip)
      simpa using b
    exact flow_bound r.pos r.cap r.mass r.inverse e c₀ r.rate.1 (Real.sqrt_le_sqrt r.rate.2)
  intro φ i l a u b w e
  obtain ⟨q,g⟩ := j.test _ i l
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr q
  refine ⟨segment_int h u.1.1 w.1.2 e,?_⟩
  rw [←sub_sub_sub_cancel_right _ _ (pair φ (Y 0)),g b w.1,g a u.1,prim,prim,
    intervalIntegral.integral_interval_sub_left (segment_int h le_rfl w.1.2 w.1.1)
      (segment_int h le_rfl u.1.2 u.1.1)]
  rfl

theorem potential_channel (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    Channel T (potentialCap C M (bound c M) (T+M^2)) τ (potential m₁ τ ν Y₁ Y₂)
      (pushed m₁ ν (densityAt m₁ Y₁ Y₂) (current m₁ τ Y₁ Y₂)) := by
  have k := (frameAt u₁ first 0 0 (left_mem_Icc.mpr zero_le_one)).large
  have y := (ps 0).span_pos.le.trans (ps 0).span_up
  have z := (density_bound v₁ d (left_mem_Icc.mpr zero_le_one) 0).1.trans
    (density_bound v₁ d (left_mem_Icc.mpr zero_le_one) 0).2
  refine ⟨v₁.clock.scale,by unfold potentialCap currentBound;positivity,
    fun t => position_ct (density_loc v₁ d t) _,?_,?_⟩
  · filter_upwards [(route v₁ d).one.rows,current_bound v₁ d,on_clock] with t r h j
    have u := density_sq v₁ d t
    have b := rms_le_bound zero_lt_one u (D:=densityBound M C) (fun x _ => by
      rw [abs_of_nonneg (density_bound v₁ d j x).1]
      exact (density_bound v₁ d j x).2)
    rw [Real.sqrt_one,one_mul] at b
    exact flow_bound r.pos r.cap r.mass r.inverse u b h.1 h.2
  intro φ i l a u b w e
  obtain ⟨q,g⟩ := potential_motion v₁ d i.continuous l u w e
  have r : (fun t => pushed m₁ ν (densityAt m₁ Y₁ Y₂) (current m₁ τ Y₁ Y₂) t φ)
      =ᵐ[volume.restrict (uIoc a b)] weightedRate φ m₁ τ ν Y₁ Y₂ := by
    rw [uIoc_of_le e,←clock_on u.1.1 w.1.2]
    exact ae_restrict_of_ae (on_clock.mono fun _ h => charge_rate v₁ d i.continuous l h)
  exact ⟨q.congr_ae r.symm,g.trans (intervalIntegral.integral_congr_ae_restrict r.symm)⟩

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Channel.pair_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Channel.lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Channel.read
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.position_channel
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.potential_channel
