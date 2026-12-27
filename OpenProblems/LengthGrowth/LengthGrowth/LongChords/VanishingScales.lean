import LengthGrowth.LongChords.ConcentratedLoss

/-! # Select a common chord scale after integrating over time -/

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

variable {μ : Measure ℝ}

theorem functional_meas (u : Distribution u₁ τ m₁ ν) (Q : Field) :
    AEMeasurable (fun t => ν t Q) clockVol := by
  have i := (u.localize (extendField Q) (extend_ct Q)).1.aemeasurable
  have e : field (extendField Q)=Q := by
    ext x
    rw [field_eq (extend_ct Q).continuousOn]
    exact extend_eq _ x.2
  rwa [e] at i

theorem moving_meas (u : Distribution u₁ τ m₁ ν) {v : ℝ → Field} (a : Continuous v) :
    AEMeasurable (fun t => ν t (v t)) clockVol := by
  obtain ⟨w,d⟩ := TopologicalSpace.exists_dense_seq Field
  let b := T+M^2
  let f := fun (n : ℕ) t => ν t (w n)+b*dist (w n) (v t)
  have m (n) : AEMeasurable (f n) clockVol :=
    (functional_meas u (w n)).add (continuous_const.mul (continuous_const.dist a)).aemeasurable
  have r (t) : (⨅ n,f n t)=ν t (v t) := by
    have l (n) : ν t (v t)≤f n t := by
      rw [show f n t=ν t (w n)+b*dist (w n) (v t) from rfl,←sub_le_iff_le_add']
      have e := (u.positive t).lip (v t) (w n)
      rw [Real.dist_eq,dist_comm] at e
      exact (le_abs_self _).trans e
    apply le_antisymm _ (le_ciInf l)
    let g := fun q : Field => ν t q+b*dist q (v t)
    have c : Continuous g := (u.positive t).ct.add
      (continuous_const.mul (continuous_id.dist continuous_const))
    have r : ∀ q,(⨅ n,f n t)≤g q := by
      intro q
      refine d.induction_on (p:=fun y => (⨅ n,f n t)≤g y) q ?_ ?_
      · exact isClosed_le continuous_const c
      exact fun n => ciInf_le (show BddBelow (Set.range (fun n => f n t)) from
        ⟨ν t (v t),forall_mem_range.mpr l⟩) n
    simpa [g] using r (v t)
  simp_rw [←r]
  exact AEMeasurable.iInf m

theorem field_joint (v : Continuous (Function.uncurry F)) :
    Continuous (fun t => field (F t)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have a : Continuous (fun z : ℝ × Icc (0:ℝ) 1 => (z.1,(z.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  apply (v.comp a).congr
  intro z
  have e : Continuous (F z.1) := v.comp (continuous_const.prodMk continuous_id)
  exact (field_eq e.continuousOn _).symm

theorem credit_meas (u : Distribution u₁ τ m₁ ν)
    (a : Continuous (Function.uncurry Y₁)) (b : Continuous (Function.uncurry Y₂)) (κ χ h) :
    AEMeasurable (fun t => credit κ (Y₁ t) (Y₂ t) χ (ν t) h) clockVol := by
  have e := field_joint (F:=fun t => remainder κ (Y₁ t) (Y₂ t) h) (rem_joint a b κ h)
  exact (moving_meas u (continuous_const.mul e)).div_const _

end Balance
end Material
end Recovery

end

/-! ## A vanishing sequence of scales from a lower bound -/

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

variable {μ : Measure ℝ}

theorem cheap_scale (p : 0<ε) (j : 0<t) (a : ∀ r,0<r → DifferentiableAt ℝ f r)
    (b : ∀ r,0<r → -K≤f r) :
    ∃ r∈Ioo (0:ℝ) t,r*deriv f r≤ε := by
  let S := f '' Ioo 0 t
  have n : S.Nonempty := (nonempty_Ioo.mpr j).image _
  have l : BddBelow S := ⟨-K,by
    rintro _ ⟨r,z,rfl⟩
    exact b r z.1⟩
  obtain ⟨_,⟨x,v,rfl⟩,m⟩ := exists_lt_of_csInf_lt n (lt_add_of_pos_right (sInf S) (half_pos p))
  have h := half_pos v.1
  have i := half_lt_self v.1
  have u : ContinuousOn f (Icc (x/2) x) := fun y q =>
    (a _ (h.trans_le q.1)).continuousAt.continuousWithinAt
  have d : DifferentiableOn ℝ f (Ioo (x/2) x) :=
    fun y q => (a _ (h.trans q.1)).differentiableWithinAt
  obtain ⟨r,o,e⟩ := exists_deriv_eq_slope f i u d
  have g : sInf S≤f (x/2) := csInf_le l (mem_image_of_mem _ ⟨h,i.trans v.2⟩)
  refine ⟨r,⟨h.trans o.1,o.2.trans v.2⟩,?_⟩
  rw [e,←mul_div_assoc,div_le_iff₀ (by linarith only [i])]
  nlinarith only [mul_le_mul_of_nonneg_left (show f x-f (x/2)≤ε/2 by linarith only [m,g])
    (h.trans o.1).le,mul_le_mul_of_nonneg_right o.2.le p.le]

theorem cheap_sequence (a : ∀ r,0<r → DifferentiableAt ℝ f r) (b : ∀ r,0<r → -K≤f r) :
    ∃ v : ℕ → ℝ,Tendsto v atTop (𝓝[>] 0) ∧
      ∀ n,v n∈Ioo 0 (step n) ∧ v n*deriv f (v n)≤step n := by
  choose v e j using fun n => cheap_scale (step_pos n) (step_pos n) a b
  have g := step_limit.mono_right nhdsWithin_le_nhds
  refine ⟨v,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (e n).1⟩,fun n => ⟨e n,j n⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun n => (e n).1.le) (fun n => (e n).2.le)

end Balance
end Material
end Recovery

end

/-! ## Control of scale difference quotients on compact subintervals -/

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

variable {μ : Measure ℝ}

structure Controlled (K : ℝ) (f : ℝ → ℝ) : Prop where
  size : ∀ t,0<t → |f t|≤K
  smooth : ∀ t,0<t → DifferentiableAt ℝ f t
  rate : ∀ t,0<t → |t*deriv f t|≤K

theorem Controlled.bound (m : Controlled K f) (j : 0<h) {x y : ℝ}
    (a : h/2<x) (b : x<y) :
    |(f y-f x)/(y-x)|≤K/(h/2) := by
  have i := half_pos j
  have p : ContinuousOn f (Icc x y) := fun z q =>
    (m.smooth _ ((i.trans a).trans_le q.1)).continuousAt.continuousWithinAt
  have d : DifferentiableOn ℝ f (Ioo x y) :=
    fun z q => (m.smooth _ ((i.trans a).trans q.1)).differentiableWithinAt
  obtain ⟨r,o,e⟩ := exists_deriv_eq_slope f b p d
  rw [←e,le_div_iff₀ i,mul_comm]
  have k := a.trans o.1
  apply (mul_le_mul_of_nonneg_right k.le (abs_nonneg _)).trans
  have v := m.rate r (i.trans k)
  rwa [abs_mul,abs_of_pos (i.trans k)] at v

theorem Controlled.slope_le (m : Controlled K f) (j : 0<h) (k : h/2<t) (l : t≠h) :
    |(f t-f h)/(t-h)|≤K/(h/2) := by
  rcases lt_or_gt_of_ne l with e|e
  · rw [←neg_div_neg_eq,neg_sub,neg_sub]
    exact m.bound j k e
  exact m.bound j (half_lt_self j) e

structure Scales (μ : Measure ℝ) (K : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ h,AEMeasurable (F h) μ
  control : ∀ᵐ t ∂μ,Controlled K (fun r => F r t)

end Balance
end Material
end Recovery

end

/-! ## Differentiation after time integration -/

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

variable {μ : Measure ℝ}

variable [IsFiniteMeasure μ]
def timeslope (F : ℝ → ℝ → ℝ) (h t) := deriv (fun r => F r t) h

theorem Scales.integrable (m : Scales μ K F) (j : 0<h) : Integrable (F h) μ := by
  apply (integrable_const K).mono' (m.meas _).aestronglyMeasurable
  filter_upwards [m.control] with t e
  rw [Real.norm_eq_abs]
  exact e.size _ j

theorem Scales.speed (m : Scales μ K F) (j : 0<h) :
    Integrable (timeslope F h) μ ∧
    HasDerivAt (fun r => ∫ t,F r t ∂μ) (∫ t,timeslope F h t ∂μ) h := by
  let V := fun r t => (F r t-F h t)/(r-h)
  have i (r) : AEStronglyMeasurable (V r) μ :=
    (((m.meas r).sub (m.meas h)).div_const _).aestronglyMeasurable
  have c : ∀ᵐ t ∂μ,Tendsto (fun r => V r t) (𝓝[≠] h) (𝓝 (timeslope F h t)) := by
    filter_upwards [m.control] with t e
    exact (hasDerivAt_iff_tendsto_slope.mp (e.smooth _ j).hasDerivAt).congr'
      (Eventually.of_forall fun r => slope_def_field _ _ _)
  have b : ∀ᶠ r in 𝓝[≠] h,∀ᵐ t ∂μ,‖V r t‖≤K/(h/2) := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (half_lt_self j))] with r z y
    filter_upwards [m.control] with t e
    rw [Real.norm_eq_abs]
    exact e.slope_le j y z
  constructor
  · apply (integrable_const (K/h)).mono' (aestronglyMeasurable_of_tendsto_ae _ i c)
    filter_upwards [m.control] with t e
    rw [Real.norm_eq_abs,le_div_iff₀ j,mul_comm]
    have v := e.rate _ j
    rwa [abs_mul,abs_of_pos j] at v
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall i) b
    (integrable_const _) c).congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds j)] with r d
  simp only [V,slope_def_field,integral_div,integral_sub (m.integrable d) (m.integrable j)]

end Balance
end Material
end Recovery

end

/-! ## One sequence of scales for a whole interval of time -/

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

variable {μ : Measure ℝ}

variable [IsFiniteMeasure μ] in

theorem Scales.choose (m : Scales μ K F) :
    ∃ v : ℕ → ℝ,Tendsto v atTop (𝓝[>] 0) ∧ ∀ n,v n∈Ioo 0 (step n) ∧
      (∫ t,v n*timeslope F (v n) t ∂μ)≤step n := by
  let f := fun r => ∫ t,F r t ∂μ
  have e (r) (j : 0<r) : DifferentiableAt ℝ f r := (m.speed j).2.differentiableAt
  have a (r) (j : 0<r) : -(-(∫ _ : ℝ,-K ∂μ))≤f r := by
    rw [neg_neg]
    apply integral_mono_ae (integrable_const _) (m.integrable j)
    filter_upwards [m.control] with t i
    exact (abs_le.mp (i.size _ j)).1
  obtain ⟨v,l,g⟩ := cheap_sequence e a
  refine ⟨v,l,fun n => ⟨(g n).1,?_⟩⟩
  rw [integral_const_mul,←(m.speed (g n).1.1).2.deriv]
  exact (g n).2

theorem credit_control (d : Slice C X V) (k : 0<κ) (u : Positive B L₁) (b : 0≤B)
    (χ) : Controlled (max (B*‖field χ‖*(2*roof C κ)) (bill C κ B χ)) (credit κ X V χ L₁) where
  size := fun _ p => (credit_bound d p u b χ κ).trans (le_max_left _ _)
  smooth := fun _ p => (credit_deriv d k p u χ).differentiableAt
  rate := fun _ p => (credit_speed_bound d k p u b χ).trans (le_max_right _ _)

theorem Controlled.scale (m : Controlled K f) (e : |a|≤D) :
    Controlled (D*|K|) (fun r => a*f r) := by
  have s : 0≤D := (abs_nonneg _).trans e
  refine ⟨fun t i => ?_,fun t i => (m.smooth t i).const_mul _,fun t i => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul e ((m.size t i).trans (le_abs_self _)) (abs_nonneg _) s
  rw [((m.smooth t i).hasDerivAt.const_mul a).deriv,mul_left_comm,abs_mul]
  exact mul_le_mul e ((m.rate t i).trans (le_abs_self _)) (abs_nonneg _) s

theorem Scales.restrict (m : Scales μ K F) (S : Set ℝ) : Scales (μ.restrict S) K F :=
  ⟨fun h => (m.meas h).restrict,ae_restrict_of_ae m.control⟩

end Balance
end Material
end Recovery

end

/-! ## The correction on the set of stopped physical time -/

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

variable {μ : Measure ℝ}

def stopFactor (m₁ τ : ℝ → ℝ) (t : ℝ) : ℝ := if 0<deriv τ t then 0 else 1/√(m₁ t)

def stopped (κ : ℝ) (χ m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ)
    (Y₁ Y₂ : ℝ → ℝ → ℝ) (h t) :=
  stopFactor m₁ τ t*credit κ (Y₁ t) (Y₂ t) χ (ν t) h

theorem stop_meas (a : AbsolutelyContinuousOnInterval m₁ 0 1) (τ) :
    AEMeasurable (stopFactor m₁ τ) clockVol := by
  have l := a.continuousOn
  rw [uIcc_of_le zero_le_one] at l
  have e : AEMeasurable m₁ clockVol :=
    (l.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have y : stopFactor m₁ τ={x | 0<deriv τ x}ᶜ.indicator (fun t => 1/√(m₁ t)) := by
    funext x
    by_cases p : 0<deriv τ x <;> simp [stopFactor,p,Set.indicator]
  rw [y]
  exact (aemeasurable_const.div (Real.continuous_sqrt.measurable.comp_aemeasurable e)).indicator
    (measurableSet_lt measurable_const (measurable_deriv τ)).compl

theorem recip_sqrt (_a : 0<m) (b : 1/m≤K) : 1/√m≤√K := by
  rw [←Real.sqrt_one,←Real.sqrt_div zero_le_one]
  exact Real.sqrt_le_sqrt b

theorem stopped_control (u : Distribution u₁ τ m₁ ν) (z : AbsolutelyContinuousOnInterval m₁ 0 1)
    (a : Trace C K (T+M^2) m₁ ν Y₁ U₁) (b : Trace C K (T+M^2) m₁ ν Y₂ U₂)
    (k : 0<κ) (χ : ℝ → ℝ) :
    ∃ D,Scales clockVol D (stopped κ χ m₁ τ ν Y₁ Y₂) := by
  let B := T+M^2
  let E := max (B*‖field χ‖*(2*roof C κ)) (bill C κ B χ)
  refine ⟨√K*|E|,fun h => (stop_meas z τ).mul (credit_meas u a.motion b.motion κ χ h),?_⟩
  filter_upwards [a.rows] with t e
  have s : Slice C (Y₁ t) (Y₂ t) := ⟨e.nonneg,e.lip,b.space t,a.loop t,b.loop t⟩
  have y : |stopFactor m₁ τ t|≤√K := by
    unfold stopFactor
    split
    · rw [abs_zero];exact Real.sqrt_nonneg _
    rw [abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr e.mass))]
    exact recip_sqrt e.mass e.inverse
  exact (credit_control s k e.pos e.cap χ).scale y

theorem stopped_rate (d : Slice C (Y₁ t) (Y₂ t)) (k : 0<κ) (p : 0<h)
    (u : Positive B (ν t)) (χ m₁ τ) :
    timeslope (stopped κ χ m₁ τ ν Y₁ Y₂) h t=
    stopFactor m₁ τ t*deriv (credit κ (Y₁ t) (Y₂ t) χ (ν t)) h :=
  ((credit_deriv d k p u χ).differentiableAt.hasDerivAt.const_mul _).deriv

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.functional_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.moving_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.field_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.cheap_scale
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.cheap_sequence
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Controlled.bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Controlled.slope_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Scales.integrable
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Scales.speed
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Scales.choose
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_control
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Controlled.scale
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Scales.restrict
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stop_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.recip_sqrt
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stopped_control
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stopped_rate
