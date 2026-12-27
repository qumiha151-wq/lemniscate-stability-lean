import LengthGrowth.LongChords.StoppedFibres

/-! # Simultaneous physical weak derivatives and an integrable majorant -/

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

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

theorem slope_control_at (p : DifferentiableAt ℝ ρ t) :
    ∀ᶠ u in 𝓝[≠] t,dist (ρ u) (ρ t)≤(|deriv ρ t|+1)*|u-t| := by
  have v := (hasDerivAt_iff_tendsto_slope.mp p.hasDerivAt).abs
  filter_upwards [v.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one)),
    self_mem_nhdsWithin] with u h i
  have e : u≠t := i
  rw [slope_def_field,abs_div] at h
  rw [Real.dist_eq]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))).mp h.le

theorem pairing_dual (p : 0<P) (j : Phase.Sq P f) :
    DualBound P (rms P f) (fun g => Phase.pair P g f) := by
  refine ⟨rms_nonneg _ _,fun _ i => (rms_pair p i j).trans_eq (mul_comm _ _),
    fun _ _ a b => first_change a b j⟩

namespace ClockPosition
variable (path : ClockPosition T P H τ Y W)
include path

theorem local_bound (w : Selection T τ ρ) (i : t∈Ioo 0 T) (q : DifferentiableAt ℝ ρ t) :
    ∀ᶠ u in 𝓝[≠] t,rms P (fun x => physical ρ Y u x-physical ρ Y t x)≤
      √(H*(|deriv ρ t|+1))*|u-t| := by
  have c := path.cap
  filter_upwards [slope_control_at q,
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds i)] with u h j
  apply le_of_sq_le_sq _ (by positivity)
  rw [rms_sq path.period,mul_pow,Real.sq_sqrt (by positivity)]
  apply (path.displacement w i j).trans
  rw [Real.dist_eq]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg c (abs_nonneg _))).trans_eq (by ring)

theorem weak (w : Selection T τ ρ) :
    ∀ᵐ t,t∈Ioo 0 T → ∀ Z,Represented P (deriv τ (ρ t)) Z (W (ρ t)) →
      Phase.Sq P Z → Reads P (physical ρ Y) t (fun g => Phase.pair P g Z) := by
  obtain ⟨E,k⟩ := dense_period path.period
  have e := ae_all_iff.mpr fun n => w.pull (path.derivative (E n) (k.1 n).1 (k.1 n).2).2
  filter_upwards [w.inverse_rule,e] with t h b i Z j g
  obtain ⟨q,c,_⟩ := h i
  apply read_dense path.period k (path.physical_sq w i) _ (Real.sqrt_nonneg _)
    (path.local_bound w i q) (pairing_dual path.period g)
  · intro n
    have a := (b n i (w.within i)).comp t q.hasDerivAt
    rw [j _ (k.1 n).1.continuous (k.1 n).2,mul_right_comm,c,one_mul] at a
    exact a
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds i)] with u b
  exact path.physical_sq w b

end ClockPosition

end Balance
end Material
end Recovery

end

/-! ## Common physical rows and an integrable majorant -/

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

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

def costClock (H : ℝ) (ρ : ℝ → ℝ) (t : ℝ) := 1+H*deriv ρ t
def account (a H : ℝ) (ρ : ℝ → ℝ) (x : ℝ) := ∫ t in a..x,costClock H ρ t

structure PhysicalRow (K H : ℝ) (τ m₁ ρ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ)
    (t : ℝ) (z : Phase.Slice P) : Prop where
  law : PhaseLaw K H (deriv τ (ρ t)) (m₁ (ρ t)) z (Y₁ (ρ t)) (Y₂ (ρ t))
  pos : 0<deriv τ (ρ t)
  cost : H≤deriv τ (ρ t)*costClock H ρ t
  one : Reads P (physical ρ Y₁) t (fun g => Phase.pair P g (z.velocity mean z.x))
  two : Reads P (physical ρ Y₂) t (fun g => Phase.pair P g (z.velocity mean z.y))

theorem ClockedPhase.rows (z : ClockedPhase T P K H τ m₁ Y₁ Y₂ W W₀) (w : Selection T τ ρ) :
    ∀ᵐ t,t∈Ioo 0 T → ∃ q : Phase.Slice P,PhysicalRow K H τ m₁ ρ Y₁ Y₂ t q := by
  filter_upwards [w.pull z.regular,w.inverse_rule,z.one.weak w,z.two.weak w] with t r j x y i
  obtain ⟨_,a,b⟩ := j i
  obtain ⟨q,u,h,k⟩ := r i (w.within i) b
  refine ⟨q,u,b,?_,x i _ h u.first.sq,y i _ k u.second.sq⟩
  rw [costClock,mul_add,mul_one,mul_left_comm _ H,a,mul_one]
  exact le_add_of_nonneg_left b.le

theorem ClockedPhase.choose_rows (z : ClockedPhase T P K H τ m₁ Y₁ Y₂ W W₀) (w : Selection T τ ρ) :
    ∃ Z : ℝ → Phase.Slice P,∀ᵐ t,t∈Ioo 0 T → PhysicalRow K H τ m₁ ρ Y₁ Y₂ t (Z t) := by
  classical
  have e := z.rows w
  obtain ⟨u,h,r⟩ := ((show ∃ᵐ t,t∈Ioo 0 T from by
    rw [frequently_ae_iff]
    simpa only [Set.ofPred_mem_eq,Real.volume_Ioo,sub_zero] using (ENNReal.ofReal_pos.mpr w.scale.span).ne').and_eventually e).exists
  obtain ⟨y,_⟩ := r h
  let s := fun t (q : Phase.Slice P) => PhysicalRow K H τ m₁ ρ Y₁ Y₂ t q
  let Z := fun t => if a : ∃ q,s t q then a.choose else y
  refine ⟨Z,?_⟩
  filter_upwards [e] with t k j
  have a : ∃ q,s t q := k j
  change s t (Z t)
  rw [show Z t=a.choose by simp only [Z,dif_pos a]]
  exact a.choose_spec

theorem Selection.clock (w : Selection T τ ρ) (p : 0≤H) (u : a<b)
    (i : G₀⊆Ioo a b) (j : ∀ᵐ t,t∈Ioo a b → t∈G₀) :
    Phase.Time.Clock a b G₀ (costClock H ρ) (account a H ρ) := by
  refine ⟨u,i,j,fun t => le_add_of_nonneg_right (mul_nonneg p w.mono.deriv_nonneg),?_,rfl⟩
  have e : MonotoneOn ρ (uIcc a b) := w.mono.monotoneOn _
  exact intervalIntegrable_const.add (e.intervalIntegrable_deriv.const_mul _)

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.local_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.weak
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockedPhase.rows
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockedPhase.choose_rows
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Selection.clock
