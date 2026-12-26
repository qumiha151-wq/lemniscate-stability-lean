import LengthGrowth.LongChords.InteriorInverse

/-! # Substitution and exclusion of stopped sets in the interior -/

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
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}

def density (f : ℝ → ℝ) (a b : ℝ) :=
  (volume.restrict (Ioc a b)).withDensity (fun x => ENNReal.ofReal (deriv f x))

theorem density_value (j : a≤b) (r : MonotoneOn f (Icc a b))
    (h : AbsolutelyContinuousOnInterval f a b) (x : ℝ) :
    density f a b (Iic x)=ENNReal.ofReal (f (max a (min b x))-f a) := by
  rw [density,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioc_inter_Iic]
  rcases le_total (min b x) a with k|k
  · rw [max_eq_left k,Ioc_eq_empty_of_le k]
    simp
  rw [max_eq_right k]
  have v := h.mono (show uIcc a (min b x) ⊆ uIcc a b by
    rw [uIcc_of_le k,uIcc_of_le j]
    exact Icc_subset_Icc le_rfl (min_le_left _ _))
  rw [←v.integral_deriv_eq_sub,intervalIntegral.integral_of_le k,
    ofReal_integral_eq_lintegral_ofReal v.intervalIntegrable_deriv.1]
  rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t l
  have p := Icc_mem_nhds l.1 (l.2.trans_le (min_le_left _ _))
  exact (derivWithin_of_mem_nhds p (f:=f)) ▸ r.derivWithin_nonneg

theorem push_interval (v : a≤b)
    (m : StrictMonoOn τ (Icc (H a) (H b))) (r : MonotoneOn H (Icc a b))
    (e : ∀ t∈Icc a b,τ (H t)=t) (x : ℝ) :
    τ ⁻¹' Iic x ∩ Ioc (H a) (H b)=Ioc (H a) (H (max a (min b x))) := by
  have i := left_mem_Icc.mpr v
  have j := right_mem_Icc.mpr v
  have k := r i j v
  have u := left_mem_Icc.mpr k
  have w := right_mem_Icc.mpr k
  rcases le_or_gt x a with l|l
  · rw [max_eq_left ((min_le_right b x).trans l),Ioc_self]
    apply eq_empty_of_forall_notMem
    rintro s ⟨r,o⟩
    exact (e a i ▸ m u (Ioc_subset_Icc_self o) o.1 : a<τ s).not_ge
      ((show τ s≤x from r).trans l)
  have c : min b x∈Icc a b := ⟨le_min v l.le,min_le_left _ _⟩
  have d : H (min b x)∈Icc (H a) (H b) := ⟨r i c c.1,r c j c.2⟩
  rw [max_eq_right c.1]
  ext s
  constructor
  · rintro ⟨y,o⟩
    have g := Ioc_subset_Icc_self o
    have p := (m.monotoneOn g w o.2).trans_eq (e _ j)
    exact ⟨o.1,le_of_not_gt fun z => (m d g z).not_ge ((le_min p y).trans_eq (e _ c).symm)⟩
  intro y
  have o : s∈Ioc (H a) (H b) := ⟨y.1,y.2.trans d.2⟩
  exact ⟨((m.monotoneOn (Ioc_subset_Icc_self o) d y.2).trans_eq
    (e _ c)).trans (min_le_right _ _),o⟩

end Transport
end Phase

end

/-! ## Absolute continuity of time change and positivity of its derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}

structure Change (a b : ℝ) (τ H : ℝ → ℝ) : Prop where
  le : a≤b
  clock : AbsolutelyContinuousOnInterval τ (H a) (H b)
  order : StrictMonoOn τ (Icc (H a) (H b))
  back : AbsolutelyContinuousOnInterval H a b
  increasing : MonotoneOn H (Icc a b)
  right : ∀ x∈Icc a b,τ (H x)=x
  left : ∀ t∈Icc (H a) (H b),H (τ t)=t

variable (r₁ : Change a b τ H)
include r₁
theorem Change.le' : H a≤H b :=
  r₁.increasing (left_mem_Icc.mpr r₁.le) (right_mem_Icc.mpr r₁.le) r₁.le

theorem Change.meas : AEMeasurable τ (volume.restrict (Ioc (H a) (H b))) := by
  apply (r₁.clock.continuousOn.mono _).aemeasurable measurableSet_Ioc
  rw [uIcc_of_le r₁.le']
  exact Ioc_subset_Icc_self

theorem Change.push :
    (volume.restrict (Ioc (H a) (H b))).map τ=density H a b := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply_of_aemeasurable r₁.meas measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioc,
    push_interval r₁.le r₁.order r₁.increasing r₁.right x,Real.volume_Ioc,
    density_value r₁.le r₁.increasing r₁.back x]

theorem Change.transfer {p : ℝ → Prop}
    (q : ∀ᵐ s,s∈Ioc a b → p s) :
    ∀ᵐ t,t∈Ioc (H a) (H b) → p (τ t) := by
  apply (ae_restrict_iff' measurableSet_Ioc).mp
  apply ae_of_ae_map r₁.meas
  rw [r₁.push,density]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_iff' measurableSet_Ioc).mpr q)

theorem Change.product :
    ∀ᵐ t,t∈Ioc (H a) (H b) → deriv H (τ t)*deriv τ t=1 ∧ 0<deriv τ t := by
  have v := r₁.transfer (p:=fun s => DifferentiableAt ℝ H s) (by
    filter_upwards [r₁.back.ae_differentiableAt] with s h k
    exact h (by rw [uIcc_of_le r₁.le]; exact Ioc_subset_Icc_self k))
  filter_upwards [v,r₁.clock.ae_differentiableAt,
    Ioo_ae_eq_Ioc (a:=H a) (b:=H b)] with s h k l j
  have i : s∈Ioo (H a) (H b) := Eq.mpr l j
  have m := Icc_mem_nhds i.1 i.2
  have e : HasDerivAt (fun x => x) (deriv H (τ s)*deriv τ s) s := by
    apply ((h j).hasDerivAt.comp s (k (by rw [uIcc_of_le r₁.le'];exact Ioc_subset_Icc_self j)).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [m] with t y
    exact (r₁.left _ y).symm
  have z := e.unique (hasDerivAt_id' s)
  have u : 0≤deriv τ s := by
    rw [←derivWithin_of_mem_nhds m]
    exact r₁.order.monotoneOn.derivWithin_nonneg
  exact ⟨z,u.lt_of_ne fun n => by rw [←n,mul_zero] at z;exact zero_ne_one z⟩

end Transport
end Phase

end

/-! ## No stopped set of positive measure on a compact physical interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}

theorem ac_inverse (h : AbsolutelyContinuousOnInterval M a b) :
    AbsolutelyContinuousOnInterval (inverse m₀ Δ M) a b := by
  have c : AbsolutelyContinuousOnInterval (fun _ => m₀) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have d : AbsolutelyContinuousOnInterval (fun t => t) a b :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  unfold inverse
  simp only [div_eq_inv_mul]
  exact ((c.add d).sub h).const_mul _

variable (z₁ : Link T Δ τ m M)
include z₁
theorem Link.change (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (l : a≤b)
    (h : AbsolutelyContinuousOnInterval M a b) :
    Change a b τ (inverse (m 0) Δ M) := by
  let H := inverse (m 0) Δ M
  obtain ⟨a₁,a₂⟩ := z₁.right i
  obtain ⟨b₁,b₂⟩ := z₁.right j
  have r : Icc a b ⊆ Ioo 0 T := Icc_subset_Ioo i.1 j.2
  have w : Icc (H a) (H b) ⊆ Icc 0 1 := Icc_subset_Icc a₁.1 b₁.2
  have v : Icc (H a) (H b) ⊆ {t | t∈Icc 0 1 ∧ τ t∈Ioo 0 T} := by
    intro t k
    exact ⟨w k,r ⟨a₂.symm.trans_le (z₁.scale.ordered a₁ (w k) k.1),
      (z₁.scale.ordered (w k) b₁ k.2).trans_eq b₂⟩⟩
  refine ⟨l,z₁.scale.ac.mono ?_,z₁.strict.mono v,ac_inverse h,z₁.increasing.monotoneOn.mono r,
    fun _ s => (z₁.right (r s)).2,fun _ s => z₁.left (w s) (v s).2⟩
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc a₁ b₁

theorem Link.no_stop (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (l : a≤b)
    (h : AbsolutelyContinuousOnInterval M a b) :
    ∀ᵐ t,t∈Ioc (inverse (m 0) Δ M a) (inverse (m 0) Δ M b) → 0<deriv τ t := by
  filter_upwards [(z₁.change i j l h).product] with t q v
  exact (q v).2

end Transport
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Transport.density_value
#print axioms LengthGrowth.LongChords.Phase.Transport.push_interval
#print axioms LengthGrowth.LongChords.Phase.Transport.Change.push
#print axioms LengthGrowth.LongChords.Phase.Transport.Change.product
#print axioms LengthGrowth.LongChords.Phase.Transport.Change.transfer
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.change
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.no_stop
