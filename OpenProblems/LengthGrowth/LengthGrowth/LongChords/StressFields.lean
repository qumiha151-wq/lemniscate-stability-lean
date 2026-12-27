import LengthGrowth.LongChords.ActiveTimes

/-! # Measurability and convergence in the space of continuous fields -/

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

open Weighted Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {H₁ : ℕ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ}

abbrev Field := C(Icc (0:ℝ) 1, ℝ)

def field (v : ℝ → ℝ) : Field := by
  classical
  exact if a : ContinuousOn v (Icc 0 1) then
    ⟨fun t => v t,continuousOn_iff_continuous_domRestrict.mp a⟩ else 0

theorem field_eq (a : ContinuousOn v (Icc 0 1)) (i : Icc (0:ℝ) 1) :
    field v i=v i := by
  unfold field
  rw [dif_pos a]
  rfl

theorem field_ct {R : ℝ → ℝ → ℝ}
    (a : ContinuousOn (Function.uncurry R) (Icc 0 1 ×ˢ Icc 0 1)) :
    Continuous fun t => field (R (trim t)) := by
  have e (t : ℝ) : ContinuousOn (R (trim t)) (Icc 0 1) :=
    a.comp (continuousOn_const.prodMk continuousOn_id) (fun _ i => ⟨trim_mem t,i⟩)
  apply ContinuousMap.continuous_of_continuous_uncurry
  have c : Continuous fun p : ℝ × Icc (0:ℝ) 1 => (trim p.1,(p.2:ℝ)) :=
    (trim_ct.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact (a.comp_continuous c (fun p => ⟨trim_mem p.1,p.2.2⟩)).congr
    (fun p => (field_eq (e p.1) p.2).symm)

theorem field_convergence {G : ℕ → ℝ → ℝ}
    (r : ∀ n,ContinuousOn (G n) (Icc 0 1))
    (s : TendstoUniformlyOn G v atTop (Icc 0 1)) :
    Tendsto (fun n => field (G n)) atTop (𝓝 (field v)) := by
  have a := s.continuousOn (Eventually.of_forall r).frequently
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro δ z
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp s _ z] with n j
  intro x
  rw [field_eq a,field_eq (r n)]
  exact j _ x.2

end Material
end Recovery

end

/-! ## Recovering a spatial field at positive-speed times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

open Weighted Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {H₁ : ℕ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ}

structure Spatial (ps : ∀ n,Flow T (k₁ n) M) (H₁ : ℕ → ℝ → ℝ → ℝ)
    (R₁ : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  joint : ∀ n,ContinuousOn (Function.uncurry (H₁ n)) (Icc 0 1 ×ˢ Icc 0 1)
  cap : ∀ n,∀ t∈Icc 0 1,∀ x∈Icc 0 1,|H₁ n t x|≤C
  limit : ∀ t∈Icc 0 1,∀ j : ℕ → ℕ,Tendsto j atTop atTop →
    ∀ D,(∀ n,(ps (j n)).loss ((ps (j n)).phys t)≤D) →
    TendstoUniformlyOn (fun n => H₁ (j n) t) (R₁ t) atTop (Icc 0 1)

def finite (H₁ : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) := field (H₁ n (trim t))

def recovered (ps : ∀ n,Flow T (k₁ n) M) (R₁ : ℝ → ℝ → ℝ) :=
  readAt (weights ps) (fun t => field (R₁ (trim t)))


variable (a₀ : Spatial ps H₁ R₁ C)
include a₀

theorem Spatial.slices (n) (i : t∈Icc 0 1) : ContinuousOn (H₁ n t) (Icc 0 1) :=
  (a₀.joint n).comp (continuousOn_const.prodMk continuousOn_id) (fun _ j => ⟨i,j⟩)

theorem Spatial.observe :
    Observes (weights ps) (finite H₁) (fun t => field (R₁ (trim t))) (T+M^2) C := by
  refine ⟨fun n t => (ps n).speed_bounds (trim t),?_,?_⟩
  · intro n t
    have c : 0≤C := (abs_nonneg _).trans
      (a₀.cap n _ (trim_mem t) _ (left_mem_Icc.mpr zero_le_one))
    apply (ContinuousMap.dist_le c).mpr
    intro x
    rw [finite,field_eq (a₀.slices n (trim_mem t))]
    simpa using a₀.cap n _ (trim_mem t) _ x.2
  · intro t l p j k s
    exact field_convergence (fun n => a₀.slices (j n) (trim_mem t))
      (a₀.limit _ (trim_mem t) j k ((T+M^2)/l)
        (fun n => (ps (j n)).loss_bound p (s n)))

theorem Spatial.equals (i : t∈Icc 0 1) (j : t∈active ps) (x : Icc (0:ℝ) 1) :
    recovered ps R₁ t x=R₁ t x := by
  have p : 0<topSpeed (weights ps) t := j
  choose k l v using a₀.observe.cross p
  have c := a₀.limit _ i k (tendsto_atTop_mono l tendsto_id) ((T+M^2)/(topSpeed (weights ps) t/2))
    (fun n => (ps (k n)).loss_bound (half_pos p) (by
      have r := (v n).le; rwa [weights,trim_eq i] at r))
  rw [recovered,readAt,if_pos p,trim_eq i]
  exact field_eq (c.continuousOn (Eventually.of_forall (fun n => a₀.slices (k n) i)).frequently) x

end Material
end Recovery

end

/-! ## Weighted recovery in the supremum metric on a full period -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

open Weighted Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {H₁ : ℕ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ}

variable (a₀ : Spatial ps H₁ R₁ C)
include a₀

theorem Spatial.strong : StronglyMeasurable (recovered ps R₁) := by
  let _ : MeasurableSpace Field := borel Field
  let _ : BorelSpace Field := ⟨rfl⟩
  have z (n) : Continuous (finite H₁ n) := field_ct (a₀.joint n)
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨a₀.observe.measurable
    (fun n => (weights_ct ps n).measurable) (fun n => (z n).measurable),?_⟩
  have i := TopologicalSpace.IsSeparable.iUnion
    (fun n => TopologicalSpace.isSeparable_range (z n))
  have j := TopologicalSpace.isSeparable_range (continuous_const (X:=ℝ) (y:=(0:Field)))
  apply (i.closure.union j).mono
  rintro _ ⟨t,rfl⟩
  by_cases b : 0<topSpeed (weights ps) t
  · left
    choose k l v using a₀.observe.cross b
    have f := a₀.observe.recover t _ (half_pos b) k (tendsto_atTop_mono l tendsto_id)
      (fun n => (v n).le)
    rw [recovered,readAt,if_pos b]
    exact mem_closure_of_tendsto f
      (Eventually.of_forall fun n => mem_iUnion.mpr ⟨k n,t,rfl⟩)
  · right
    rw [recovered,readAt,if_neg b]
    exact ⟨t,rfl⟩

theorem Spatial.weighted :
    Tendsto (fun n => ∫ t,(ps n).alpha t*
        dist (field (H₁ n t)) (recovered ps R₁ t)^2 ∂clockVol) atTop (𝓝 0) := by
  have o := a₀.observe
  have f (n) : Measurable (fun x => weights ps n x*
      dist (finite H₁ n x) (recovered ps R₁ x)^2) :=
    (weights_ct ps n).measurable.mul
      (((field_ct (a₀.joint n)).stronglyMeasurable.dist a₀.strong).measurable.pow_const 2)
  have i (n) (t) :
      ‖weights ps n t*dist (finite H₁ n t) (recovered ps R₁ t)^2‖≤(T+M^2)*((2*C)^2+1) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (o.weight n t).1 (sq_nonneg _))]
    exact (o.cost n t).trans (mul_le_mul_of_nonneg_right (o.weight _ _).2 (by positivity))
  have h := tendsto_integral_of_dominated_convergence (μ:=clockVol)
    (fun _ => (T+M^2)*((2*C)^2+1)) (fun n => (f n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (i n)) (Eventually.of_forall o.convergence)
  rw [integral_zero] at h
  apply h.congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x m
  rw [weights,finite,trim_eq (Ioc_subset_Icc_self m)]

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.field_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.field_convergence
#print axioms LengthGrowth.LongChords.Recovery.Material.Spatial.observe
#print axioms LengthGrowth.LongChords.Recovery.Material.Spatial.equals
#print axioms LengthGrowth.LongChords.Recovery.Material.Spatial.strong
#print axioms LengthGrowth.LongChords.Recovery.Material.Spatial.weighted
