import LengthGrowth.LongChords.ClockTests

/-! # Weak-star convergence and the essential support of physical time -/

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

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

open Phase.Time
open Evolution.IntervalTests

abbrev clockVol := volume.restrict (Ioc (0:ℝ) 1)

theorem square_approx (j : Integrable f clockVol) :
    ∃ u : ℕ → ℝ → ℝ,(∀ n,Phase.Sq 1 (u n)) ∧
      Tendsto (fun n => ∫ x,|f x-u n x| ∂clockVol) atTop (𝓝 0) := by
  let g := j.aemeasurable.mk f
  have e : f=ᵐ[clockVol] g := j.aemeasurable.ae_eq_mk
  have r : Measurable g := j.aemeasurable.measurable_mk
  let u (n : ℕ) (x : ℝ) := if |g x|≤n then g x else 0
  have v (n) : Measurable (u n) :=
    Measurable.ite (measurableSet_le (show Measurable (fun x => |g x|) by simpa only [Real.norm_eq_abs] using r.norm) measurable_const) r measurable_const
  have b (n : ℕ) (x) : |u n x|≤n := by
    unfold u
    split_ifs with h
    · exact h
    simp
  have i (n) : Integrable (u n) clockVol :=
    (integrable_const (n:ℝ)).mono' (v n).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact b n x)
  refine ⟨u,fun n => (square_bound ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mpr (i n)) (Eventually.of_forall (b n))).1,?_⟩
  rw [←show (∫ _x,(0:ℝ) ∂clockVol)=0 from integral_zero ..]
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => (j.sub (i n)).abs.aestronglyMeasurable) j.abs
  · intro n
    filter_upwards [e] with x h
    simp only [Real.norm_eq_abs,abs_abs,Pi.sub_apply,h,u]
    split_ifs <;> simp
  · filter_upwards [e] with x h
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g x|)]
      with n o
    simp only [Pi.sub_apply,u,if_pos o,h,sub_self,abs_zero]

end Material
end Recovery

end

/-! ## Uniform control of testing errors -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

open Phase.Time
open Evolution.IntervalTests


theorem test_error (j : Integrable f clockVol) (k : Integrable g clockVol)
    (w : Integrable q clockVol) (b : ∀ᵐ x ∂clockVol,|q x|≤C) :
    dist (∫ x,f x*q x ∂clockVol) (∫ x,g x*q x ∂clockVol) ≤
      (∫ x,|f x-g x| ∂clockVol)*C := by
  have z : ∀ᵐ x ∂clockVol,‖q x‖≤C := by simpa only [Real.norm_eq_abs]
  have i := j.bdd_mul w.aestronglyMeasurable z
  have l := k.bdd_mul w.aestronglyMeasurable z
  simp only [mul_comm _ (q _)]
  rw [dist_eq_norm,←integral_sub i l,←integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (i.sub l).norm ((j.sub k).abs.mul_const C)
  filter_upwards [b] with x a
  simp only [Pi.sub_apply,Real.norm_eq_abs,←mul_sub,abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left a (abs_nonneg _)

end Material
end Recovery

end

/-! ## Weak-star convergence of the speeds against every integrable test -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

open Phase.Time
open Evolution.IntervalTests

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl

theorem weak_star (j : Integrable f clockVol) :
    Tendsto (fun n => ∫ s,f s*(ps n).alpha s ∂clockVol) atTop
      (𝓝 (∫ s,f s*deriv τ s ∂clockVol)) := by
  obtain ⟨u,k,w⟩ := square_approx j
  have o : Tendsto (fun n => (∫ x,|f x-u n x| ∂clockVol)*(T+M^2)) atTop (𝓝 0) := by
    simpa using w.mul_const (T+M^2)
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have p : 0<ε/3 := by positivity
  obtain ⟨n,a⟩ := (o.eventually (gt_mem_nhds p)).exists
  have z (r : ℝ → ℝ) (b : Integrable r clockVol)
      (l : ∀ᵐ x ∂clockVol,r x∈Icc 0 (T+M^2)) :
      dist (∫ s,f s*r s ∂clockVol) (∫ s,u n s*r s ∂clockVol)<ε/3 :=
    (test_error j (k n).1.1 b (l.mono fun _ i => (abs_of_nonneg i.1).trans_le i.2)).trans_lt a
  have g := z (deriv τ) cl.scale.ac.intervalIntegrable_deriv.1 (by
    rw [clockVol,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ i => cl.bounds i)
  filter_upwards [Metric.tendsto_nhds.mp (cl.weak_square (k n)) _ p] with m r
  have h := z (ps m).alpha ((ps m).alpha_ct.intervalIntegrable_of_Icc zero_le_one).1
    (Eventually.of_forall (ps m).speed_bounds)
  apply (dist_triangle _ (∫ s,u n s*(ps m).alpha s ∂clockVol) _).trans_lt
  apply lt_of_le_of_lt (add_le_add le_rfl
    (dist_triangle_right _ _ (∫ s,u n s*deriv τ s ∂clockVol)))
  change dist (∫ s,u n s*(ps m).alpha s ∂clockVol) (∫ s,u n s*deriv τ s ∂clockVol)<ε/3 at r
  linarith only [h,r,g]

end Clocks

end Material
end Recovery

end

/-! ## The set of times recurring with positive speed -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

def trim (t : ℝ) := max 0 (min 1 t)
theorem trim_mem (t) : trim t∈Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem trim_ct : Continuous trim := continuous_const.max (continuous_const.min continuous_id)
theorem trim_eq (i : t∈Icc 0 1) : trim t=t := by
  rw [trim,min_eq_right i.2,max_eq_right i.1]

def weights (ps : ∀ n,Flow T (k₁ n) M) (n : ℕ) (t : ℝ) := (ps n).alpha (trim t)

def active (ps : ∀ n,Flow T (k₁ n) M) := {t | 0<Weighted.topSpeed (weights ps) t}

theorem weights_ct (ps : ∀ n,Flow T (k₁ n) M) (n) : Continuous (weights ps n) :=
  (ps n).alpha_ct.comp_continuous trim_ct trim_mem

theorem active_meas (ps : ∀ n,Flow T (k₁ n) M) : MeasurableSet (active ps) :=
  measurableSet_lt measurable_const (Measurable.limsup fun n => (weights_ct ps n).measurable)

theorem inactive {t : ℝ} (i : t∈Icc 0 1) (e : t∉active ps) :
    Tendsto (fun n => (ps n).alpha t) atTop (𝓝 0) := by
  have j : limsup (fun n => (ps n).alpha t) atTop≤0 := by
    simpa only [active,mem_ofPred_eq,Weighted.topSpeed,weights,trim_eq i,not_lt] using e
  exact tendsto_order.mpr ⟨fun _ k =>
    Eventually.of_forall (fun n => k.trans_le ((ps n).speed_bounds t).1),
    fun _ k => eventually_lt_of_limsup_lt (j.trans_lt k)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => ((ps n).speed_bounds t).2))⟩

end Material
end Recovery

end

/-! ## The limiting physical clock is carried by the active set -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}

open Phase.Time
open Evolution.IntervalTests

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl

theorem supported :
    ∀ᵐ t ∂clockVol,0<deriv τ t → t∈active ps := by
  let g := (active ps)ᶜ.indicator (fun _ => (1:ℝ))
  have h : Integrable g clockVol := (integrable_const _).indicator (active_meas ps).compl
  have u : Tendsto (fun n => ∫ s,g s*(ps n).alpha s ∂clockVol) atTop (𝓝 0) := by
    rw [←show (∫ _x,(0:ℝ) ∂clockVol)=0 from integral_zero ..]
    refine tendsto_integral_of_dominated_convergence (fun _ => T+M^2) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (h.aestronglyMeasurable.mul
        ((ps n).alpha_ct.intervalIntegrable_of_Icc zero_le_one).1.aestronglyMeasurable)
    · intro n
      filter_upwards with t
      obtain ⟨v,w⟩ := (ps n).speed_bounds t
      by_cases e : t∈active ps
      · simpa [g,e] using v.trans w
      simpa [g,e,abs_of_nonneg v] using w
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t i
      by_cases e : t∈active ps
      · simp [g,e]
      simpa [g,e] using inactive (Ioc_subset_Icc_self i) e
  have a : ∀ᵐ x ∂clockVol,deriv τ x∈Icc 0 (T+M^2) := by
    rw [clockVol,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ i => cl.bounds i
  have r := tendsto_nhds_unique (cl.weak_star h) u
  have d : Integrable (fun x => g x*deriv τ x) clockVol := by
    simp only [mul_comm (g _)]
    apply h.bdd_mul cl.scale.ac.intervalIntegrable_deriv.1.aestronglyMeasurable (c:=T+M^2)
    filter_upwards [a] with x b
    rw [Real.norm_eq_abs,abs_of_nonneg b.1];exact b.2
  have j : ∀ᵐ x ∂clockVol,0≤g x*deriv τ x := a.mono fun x i =>
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) i.1
  have z := (integral_eq_zero_iff_of_nonneg_ae j d).mp r
  filter_upwards [z] with t l
  intro p
  by_contra e
  have c : deriv τ t=0 := by simpa [g,e] using l
  exact p.ne' c

end Clocks

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.square_approx
#print axioms LengthGrowth.LongChords.Recovery.Material.test_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.weak_star
#print axioms LengthGrowth.LongChords.Recovery.Material.active_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.inactive
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.supported
