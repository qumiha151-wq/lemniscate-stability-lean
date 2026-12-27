import LengthGrowth.LongChords.MovingStress

/-! # Measurable extraction at positive clock speeds and weighted recovery -/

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

namespace Weighted
variable {H : Type*} [MetricSpace H] [Zero H]
variable {A₀ : ℕ → ℝ → ℝ} {Z₀ : ℕ → ℝ → H} {V₀ : ℝ → H}

structure Observes (A₀ : ℕ → ℝ → ℝ) (Z₀ : ℕ → ℝ → H) (V₀ : ℝ → H) (B C : ℝ) : Prop where
  weight : ∀ n t,A₀ n t∈Icc 0 B
  size : ∀ n t,dist (Z₀ n t) 0≤C
  recover : ∀ t,∀ a : ℝ,0<a → ∀ j : ℕ → ℕ,Tendsto j atTop atTop →
    (∀ n,a≤A₀ (j n) t) → Tendsto (fun n => Z₀ (j n) t) atTop (𝓝 (V₀ t))

def topSpeed (A₀ : ℕ → ℝ → ℝ) (t : ℝ) := limsup (fun n => A₀ n t) atTop

def readAt (A₀ : ℕ → ℝ → ℝ) (V₀ : ℝ → H) (t : ℝ) :=
  if 0<topSpeed A₀ t then V₀ t else 0

variable (o : Observes A₀ Z₀ V₀ D C)
include o

theorem Observes.cross (h : 0<topSpeed A₀ t) (m : ℕ) :
    ∃ n≥m,topSpeed A₀ t/2<A₀ n t := by
  have i : ∃ᶠ n in atTop,topSpeed A₀ t/2<A₀ n t :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n => (o.weight n t).1)) (half_lt_self h)
  exact ((eventually_ge_atTop m).and_frequently i).exists

theorem Observes.value_bound (t) : dist (readAt A₀ V₀ t) 0≤C := by
  unfold readAt
  split_ifs with h
  · choose j l v using o.cross h
    have a := o.recover t _ (half_pos h) j (tendsto_atTop_mono l tendsto_id) (fun n => (v n).le)
    exact le_of_tendsto' (a.dist tendsto_const_nhds) (fun n => o.size (j n) t)
  · rw [dist_self]
    exact dist_nonneg.trans (o.size 0 t)

theorem Observes.stopped (h : ¬0<topSpeed A₀ t) : Tendsto (fun n => A₀ n t) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ k => Eventually.of_forall (fun n => k.trans_le (o.weight n t).1)
  exact fun _ k => eventually_lt_of_limsup_lt ((not_lt.mp h).trans_lt k)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (o.weight n t).2))

end Weighted
end Material
end Recovery

end

/-! ## A measurable selection of clock times from the original sequence -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Weighted
variable {H : Type*} [MetricSpace H] [Zero H]
variable {A₀ : ℕ → ℝ → ℝ} {Z₀ : ℕ → ℝ → H} {V₀ : ℝ → H}

variable (o : Observes A₀ Z₀ V₀ D C)
include o

variable [MeasurableSpace H] [BorelSpace H] (ma : ∀ n,Measurable (A₀ n))
  (mz : ∀ n,Measurable (Z₀ n))
include ma mz

theorem Observes.measurable : Measurable (readAt A₀ V₀) := by
  classical
  let pick (m n : ℕ) (t : ℝ) := m≤n ∧ (¬0<topSpeed A₀ t ∨ topSpeed A₀ t/2<A₀ n t)
  have found (m) (t) : ∃ n,pick m n t := by
    by_cases h : 0<topSpeed A₀ t
    · obtain ⟨n,p,q⟩ := o.cross h m
      exact ⟨n,p,Or.inr q⟩
    exact ⟨m,le_rfl,Or.inl h⟩
  have a : Measurable (topSpeed A₀) := Measurable.limsup ma
  have g : MeasurableSet {t | 0<topSpeed A₀ t} := measurableSet_lt measurable_const a
  have b (m n) : MeasurableSet {t | pick m n t} :=
    (MeasurableSet.const _).inter (g.compl.union
      (measurableSet_lt (a.div_const 2) (ma n)))
  let seq (m) := {t | 0<topSpeed A₀ t}.indicator
    (fun t => Z₀ (Nat.find (found m t)) t)
  have f (m) : Measurable (seq m) :=
    (Measurable.find mz (b m) (found m)).indicator g
  apply measurable_of_tendsto_metrizable f
  apply tendsto_pi_nhds.mpr
  intro t
  by_cases h : 0<topSpeed A₀ t
  · let j (m) := Nat.find (found m t)
    have k (m) : pick m (j m) t := Nat.find_spec (found m t)
    have r := o.recover t _ (half_pos h) j
      (tendsto_atTop_mono (fun m => (k m).1) tendsto_id)
      (fun m => ((k m).2.resolve_left (not_not.mpr h)).le)
    simpa only [seq,indicator_of_mem (show t∈{t | 0<topSpeed A₀ t} from h),readAt,
      if_pos h,j] using r
  · simpa only [seq, indicator_of_notMem (show t∉{t | 0<topSpeed A₀ t} from h),
      readAt,if_neg h] using (tendsto_const_nhds (x:=(0:H)) (f:=atTop (α:=ℕ)))

end Weighted
end Material
end Recovery

end

/-! ## Pointwise weighted convergence even at vanishing speeds -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Weighted
variable {H : Type*} [MetricSpace H] [Zero H]
variable {A₀ : ℕ → ℝ → ℝ} {Z₀ : ℕ → ℝ → H} {V₀ : ℝ → H}

variable (o : Observes A₀ Z₀ V₀ D C)
include o

theorem Observes.cost (n : ℕ) (t) :
    A₀ n t*dist (Z₀ n t) (readAt A₀ V₀ t)^2≤A₀ n t*((2*C)^2+1) := by
  have l := (dist_triangle_right (Z₀ n t) (readAt A₀ V₀ t) 0).trans
    (add_le_add (o.size n t) (o.value_bound t))
  rw [←two_mul] at l
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ dist_nonneg l 2).trans (le_add_of_nonneg_right zero_le_one)) (o.weight n t).1

theorem Observes.convergence (t : ℝ) :
    Tendsto (fun n => A₀ n t*dist (Z₀ n t) (readAt A₀ V₀ t)^2) atTop (𝓝 0) := by
  have a (n) : 0≤A₀ n t*dist (Z₀ n t) (readAt A₀ V₀ t)^2 :=
    mul_nonneg (o.weight n t).1 (sq_nonneg _)
  by_cases h : 0<topSpeed A₀ t
  · apply tendsto_order.mpr
    refine ⟨fun _ p => Eventually.of_forall (fun n => p.trans_le (a n)),?_⟩
    intro δ p
    by_contra u
    simp only [eventually_atTop,not_exists,not_forall,not_lt] at u
    choose j q b using u
    have k (n) : δ/((2*C)^2+1)≤A₀ (j n) t :=
      (div_le_iff₀ (by positivity)).mpr ((b n).trans (o.cost _ _))
    have z := o.recover t _ (by positivity) j (tendsto_atTop_mono q tendsto_id) k
    have y : Tendsto (fun n => D*dist (Z₀ (j n) t) (V₀ t)^2) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_dist_tendsto_zero.mp z).pow 2).const_mul D
    obtain ⟨n,r⟩ := (y.eventually (gt_mem_nhds p)).exists
    have e := b n
    rw [readAt,if_pos h] at e
    exact r.not_ge (e.trans (mul_le_mul_of_nonneg_right (o.weight _ _).2 (sq_nonneg _)))
  exact squeeze_zero a (fun n => o.cost n t)
    (by simpa using (o.stopped h).mul_const ((2*C)^2+1))

end Weighted
end Material
end Recovery

end

/-! ## Integrating the weighted squared distance -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Weighted
variable {H : Type*} [MetricSpace H] [Zero H]
variable {A₀ : ℕ → ℝ → ℝ} {Z₀ : ℕ → ℝ → H} {V₀ : ℝ → H}

variable (o : Observes A₀ Z₀ V₀ D C)
include o

variable [MeasurableSpace H] [BorelSpace H] (ma : ∀ n,Measurable (A₀ n))
  (mz : ∀ n,Measurable (Z₀ n))
include ma mz

theorem Observes.integral [SecondCountableTopology H] {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ t,A₀ n t*dist (Z₀ n t) (readAt A₀ V₀ t)^2 ∂μ)
      atTop (𝓝 0) := by
  have f (n) := ((ma n).mul (((mz n).dist (o.measurable ma mz)).pow_const 2)).aestronglyMeasurable (μ:=μ)
  have i (n) (t) :
      ‖A₀ n t*dist (Z₀ n t) (readAt A₀ V₀ t)^2‖≤D*((2*C)^2+1) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (o.weight n t).1 (sq_nonneg _))]
    exact (o.cost n t).trans (mul_le_mul_of_nonneg_right (o.weight _ _).2 (by positivity))
  simpa only [integral_zero,Pi.mul_apply] using tendsto_integral_of_dominated_convergence
    (fun _ => D*((2*C)^2+1)) f (integrable_const _)
    (fun n => Eventually.of_forall (i n)) (Eventually.of_forall o.convergence)

end Weighted
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Weighted.Observes.value_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Weighted.Observes.stopped
#print axioms LengthGrowth.LongChords.Recovery.Material.Weighted.Observes.measurable
#print axioms LengthGrowth.LongChords.Recovery.Material.Weighted.Observes.convergence
#print axioms LengthGrowth.LongChords.Recovery.Material.Weighted.Observes.integral
