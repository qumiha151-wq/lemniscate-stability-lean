import LengthGrowth.LongChords.ClockedPhase

/-! # Change of measure and the two increment estimate -/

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

structure Selection (T : ℝ) (τ ρ : ℝ → ℝ) : Prop where
  scale : Phase.Transport.Scale T τ
  mono : Monotone ρ
  val : ∀ t,ρ t∈Icc (0:ℝ) 1
  right : ∀ t∈Icc 0 T,τ (ρ t)=t

theorem select_clock (j : Phase.Transport.Scale T τ) : ∃ ρ,Selection T τ ρ := by
  classical
  let k := fun t => max (0:ℝ) (min T t)
  have m : Monotone k := monotone_const.max (monotone_const.min monotone_id)
  have a (t) : ∃ s∈Icc (0:ℝ) 1,τ s=k t := j.onto
    ⟨le_max_left _ _,max_le j.span.le (min_le_left _ _)⟩
  let pick := fun x => if h : ∃ s∈Icc (0:ℝ) 1,τ s=x then h.choose else 0
  let r := fun t => pick (k t)
  have r_eq (t) : r t=(a t).choose := by simp only [r,pick,dif_pos (a t)]
  have u (t) : r t∈Icc (0:ℝ) 1 := by rw [r_eq];exact (a t).choose_spec.1
  have v (t) : τ (r t)=k t := by rw [r_eq];exact (a t).choose_spec.2
  refine ⟨r,j,?_,u,?_⟩
  · intro x y b
    rcases (m b).eq_or_lt with e|e
    · have z : r x=r y := by simp only [r,e]
      exact z.le
    by_contra! g
    exact e.not_ge ((v y).symm.trans_le ((j.ordered (u _) (u _) g.le).trans_eq (v _)))
  intro t b
  simp only [v,k,min_eq_right b.2,max_eq_right b.1]

namespace Selection
variable (w : Selection T τ ρ)
include w

theorem within (i : t∈Ioo 0 T) : ρ t∈inside T τ :=
  ⟨w.val _,by rwa [w.right _ (Ioo_subset_Icc_self i)]⟩

theorem lt (i : t∈Icc 0 T) (u : s∈Icc (0:ℝ) 1) (j : t<τ s) : ρ t<s := by
  by_contra! e
  exact j.not_ge ((w.scale.ordered u (w.val _) e).trans_eq (w.right _ i))

theorem push :
    (volume.restrict (Ioc 0 T)).map ρ=Phase.Transport.density τ 0 1 := by
  apply Measure.ext_of_Iic
  intro y
  let a := max 0 (min 1 y)
  have l : a∈Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have v : τ a≤T := (w.scale.ordered l (right_mem_Icc.mpr zero_le_one) l.2).trans_eq w.scale.finish
  rw [Measure.map_apply w.mono.measurable measurableSet_Iic,Measure.restrict_apply' measurableSet_Ioc,
    Phase.Transport.density_value zero_le_one w.scale.ordered w.scale.ac,w.scale.start]
  change volume (ρ ⁻¹' Iic y ∩ Ioc 0 T)=ENNReal.ofReal (τ a-0)
  apply le_antisymm
  · rw [←Real.volume_Ioc]
    apply measure_mono
    rintro t ⟨e,h⟩
    have b : ρ t≤a := (le_min (w.val t).2 (show ρ t≤y from e)).trans (le_max_right _ _)
    exact ⟨h.1,(w.right _ (Ioc_subset_Icc_self h)).symm.trans_le (w.scale.ordered (w.val _) l b)⟩
  rw [←Real.volume_Ioo]
  apply measure_mono
  intro t h
  have g : t∈Ioc 0 T := ⟨h.1,h.2.le.trans v⟩
  refine ⟨?_,g⟩
  have k := w.lt (Ioc_subset_Icc_self g) l h.2
  rcases lt_max_iff.mp k with d|d
  · exact ((w.val t).1.not_gt d).elim
  exact d.le.trans (min_le_right _ _)

theorem pull {p : ℝ → Prop} (j : ∀ᵐ s ∂clockVol,p s) :
    ∀ᵐ t,t∈Ioo 0 T → p (ρ t) := by
  have e : ∀ᵐ t ∂volume.restrict (Ioc 0 T),p (ρ t) := by
    apply ae_of_ae_map w.mono.measurable.aemeasurable
    rw [w.push,Phase.Transport.density]
    exact (withDensity_absolutelyContinuous _ _).ae_le j
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp e] with t h k
  exact h (Ioo_subset_Ioc_self k)

theorem inverse_rule :
    ∀ᵐ t,t∈Ioo 0 T → DifferentiableAt ℝ ρ t ∧
      deriv τ (ρ t)*deriv ρ t=1 ∧ 0<deriv τ (ρ t) := by
  filter_upwards [w.mono.ae_differentiableAt,
    w.pull (ac_diff zero_lt_one w.scale.ac)] with t q r i
  have j := w.within i
  have z : HasDerivAt (fun x => x) (deriv τ (ρ t)*deriv ρ t) t := by
    apply ((r i).hasDerivAt.comp t q.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds i] with x h
    exact (w.right _ (Ioo_subset_Icc_self h)).symm
  have b := z.unique (hasDerivAt_id' t)
  have u := inside_strict w.scale j
  have h : 0≤deriv τ (ρ t) := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds u.1 u.2)]
    exact w.scale.ordered.derivWithin_nonneg
  exact ⟨q,b,h.lt_of_ne fun e => by rw [←e,zero_mul] at b;exact zero_ne_one b⟩

end Selection

end Balance
end Material
end Recovery

end

/-! ## Scalar interval estimates and duality -/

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

theorem integral_square_barrier (r : a≤b) (i : AbsolutelyContinuousOnInterval f a b)
    (j : IntervalIntegrable g volume a b)
    (h : ∀ᵐ s ∂volume.restrict (Ioc a b),deriv f s^2≤g s) :
    (f b-f a)^2≤(b-a)*(∫ x in a..b,g x) := by
  rcases r.eq_or_lt with u|u
  · simp [u]
  let c := (f b-f a)/(b-a)
  have e : (∫ x in a..b,2*c*deriv f x-c^2)≤∫ x in a..b,g x := by
    rw [intervalIntegral.integral_of_le r,intervalIntegral.integral_of_le r]
    apply integral_mono_ae ((i.intervalIntegrable_deriv.const_mul (2*c)).sub
      (intervalIntegrable_const (c:=c^2))).1 j.1
    filter_upwards [h] with x y
    change 2*c*deriv f x-c^2≤g x
    nlinarith only [y,sq_nonneg (deriv f x-c)]
  rw [intervalIntegral.integral_sub (i.intervalIntegrable_deriv.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,i.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul] at e
  apply le_trans _ (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr r))
  have p := sub_pos.mpr u
  apply le_of_eq
  unfold c
  field_simp
  ring

theorem circle_sq (k : Continuous f) : Phase.Sq P f := Phase.Sq.of_cont k.continuousOn

theorem rms_from_tests (p : 0<P) (e : DenseTests P E₁) (i : Phase.Sq P g)
    (j : Phase.Sq P f) (k : 0≤D)
    (h : ∀ n,(Phase.pair P (E₁ n) f-Phase.pair P (E₁ n) g)^2≤D*Phase.normSq P (E₁ n)) :
    Phase.normSq P (fun x => f x-g x)≤D := by
  have r : rms P (fun x => f x-g x)≤√D := by
    apply rms_dual p e (sq_sub j i) (Real.sqrt_nonneg _)
    intro n
    rw [←Phase.pair_change (circle_sq (e.1 n).1.continuous) j i]
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (rms_nonneg _ _))
    rw [sq_abs,mul_pow,rms_sq p,Real.sq_sqrt k]
    exact h _
  simpa only [rms_sq p,Real.sq_sqrt k] using pow_le_pow_left₀ (rms_nonneg _ _) r 2

theorem obs_sq (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g) :
    Phase.pair P f g^2≤Phase.normSq P f*Phase.normSq P g := by
  simpa only [sq_abs,mul_pow,rms_sq p] using pow_le_pow_left₀ (abs_nonneg _) (rms_pair p i j) 2

theorem speed_sq (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g)
    (e : α*Phase.normSq P g≤H) (w : 0≤α) :
    (α*Phase.pair P f g)^2≤(H*Phase.normSq P f)*α := by
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (obs_sq p i j) (sq_nonneg α)).trans
  have r : 0≤Phase.normSq P f := by rw [←rms_sq p];exact sq_nonneg _
  exact le_trans (le_of_eq (by ring : α^2*(Phase.normSq P f*Phase.normSq P g)=
    (α*Phase.normSq P g)*(Phase.normSq P f*α))) (by
      rw [mul_assoc H]
      exact mul_le_mul_of_nonneg_right e (mul_nonneg r w))

end Balance
end Material
end Recovery

end

/-! ## Clock and physical increments in the displacement estimate -/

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

namespace ClockPosition
variable (path : ClockPosition T P H τ Y W)
include path

theorem clock_bound (i : ContDiff ℝ 1 φ) (j : Function.Periodic φ P) :
    ∀ᵐ s ∂clockVol,s∈inside T τ →
      deriv (obs P φ Y) s^2≤(H*Phase.normSq P φ)*deriv τ s := by
  filter_upwards [(path.derivative _ i j).2,path.frozen,path.transport] with s h b e k
  rw [(h k).deriv]
  by_cases w : 0<deriv τ s
  · obtain ⟨Z,a,d,v⟩ := e k w
    rw [a _ i.continuous j]
    exact speed_sq path.period (circle_sq i.continuous) d v w.le
  have y := inside_strict path.scale k
  have a : 0≤deriv τ s := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds y.1 y.2)]
    exact path.scale.ordered.derivWithin_nonneg
  rw [b w,(le_of_not_gt w).antisymm a]
  simp

theorem clock_step (i : ContDiff ℝ 1 φ) (j : Function.Periodic φ P)
    (r : s∈inside T τ) (v : t∈inside T τ) (h : s≤t) :
    (Phase.pair P φ (Y t)-Phase.pair P φ (Y s))^2≤
      H*(t-s)*(τ t-τ s)*Phase.normSq P φ := by
  obtain ⟨_,a⟩ := (path.derivative _ i j).1
  have l : uIcc s t⊆inside T τ := by
    rw [uIcc_of_le h]
    exact fun _ => inside_between path.scale r v
  have k : uIcc s t⊆uIcc (0:ℝ) 1 := fun x p => Icc_subset_uIcc (l p).1
  have q := path.scale.ac.mono k
  have e := q.intervalIntegrable_deriv.const_mul (H*Phase.normSq P φ)
  have b : ∀ᵐ x ∂volume.restrict (Ioc s t),deriv (obs P φ Y) x^2≤(H*Phase.normSq P φ)*deriv τ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp (path.clock_bound i j))] with x y z
    have m := l (Icc_subset_uIcc (Ioc_subset_Icc_self y))
    have u := inside_strict path.scale m
    exact z (Ioo_subset_Ioc_self u) m
  apply (integral_square_barrier h (a.mono l).absolutelyContinuousOnInterval e b).trans
  rw [intervalIntegral.integral_const_mul,q.integral_deriv_eq_sub]
  exact le_of_eq (by ring)

theorem clock_motion (r : s∈inside T τ) (v : t∈inside T τ) (h : s≤t) :
    Phase.normSq P (fun x => Y t x-Y s x)≤H*(t-s)*(τ t-τ s) := by
  obtain ⟨_,k⟩ := dense_period path.period
  apply rms_from_tests path.period k (circle_sq (path.space s r).1) (circle_sq (path.space t v).1)
  · exact mul_nonneg (mul_nonneg path.cap (sub_nonneg.mpr h))
      (sub_nonneg.mpr (path.scale.ordered r.1 v.1 h))
  exact fun n => path.clock_step (k.1 n).1 (k.1 n).2 r v h

end ClockPosition

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.select_clock
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Selection.push
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Selection.pull
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Selection.inverse_rule
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.integral_square_barrier
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_from_tests
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.obs_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.speed_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.clock_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.clock_motion
