import LengthGrowth.LongChords.CumulativeLoss

/-! # One spatial loss for all continuous tests and all measurable time sets -/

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

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

variable {D₁ : ℝ → Field → ℝ} {L : ℕ → ℝ → Field → ℝ}

def slopeAt (D₁ : ℝ → Field → ℝ) (t r : ℝ) (q) := (D₁ (t+r) q-D₁ t q)/r
theorem Cumulative.slope (d : Cumulative B D₁) (t) (j : 0<r) :
    Positive B (slopeAt D₁ t r) := by
  have h := d.inc t (t+r) (by linarith)
  constructor
  · intro q v
    unfold slopeAt
    rw [show D₁ (t+r) (q+v)-D₁ t (q+v)=_ from h.add q v,add_div]
  · intro c q
    unfold slopeAt
    rw [show D₁ (t+r) (c • q)-D₁ t (c • q)=_ from h.scale c q,mul_div_assoc]
  · exact fun q i => div_nonneg (h.pos q i) j.le
  intro q
  rw [slopeAt,abs_div,abs_of_pos j,div_le_iff₀ j]
  exact (h.bound q).trans_eq (by ring)

theorem Cumulative.lipschitz (b : 0≤B) (d : Cumulative B D₁) (q : Field) :
    LipschitzWith (B*‖q‖).toNNReal (fun t => D₁ t q) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.coe_toNNReal _ (by positivity)]
  exact d.time q s t
end Dissipation
end Material
end Recovery

end

/-! ## A common positive functional at each time -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

variable {D₁ : ℝ → Field → ℝ} {L : ℕ → ℝ → Field → ℝ}

def step (n : ℕ) : ℝ := 1/(n+1:ℝ)
theorem step_pos (n) : 0<step n := by unfold step;positivity
theorem step_limit : Tendsto step atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => (step_pos n).ne'⟩

theorem Cumulative.density (b : 0≤B) (d : Cumulative B D₁) (s) :
    ∃ L₁ : Field → ℝ,Positive B L₁ ∧ ∀ q, DifferentiableAt ℝ (fun t => D₁ t q) s →
      deriv (fun t => D₁ t q) s=L₁ q := by
  let F (n) := slopeAt D₁ s (step n)
  have p (n) : Positive B (F n) := d.slope _ (step_pos n)
  obtain ⟨j,i,L₁,y⟩ := diagonal F (fun z => ⟨_,fun n => (p n).bound z⟩)
    (fun z => ⟨B,b,fun n w _ => (p n).lip z w⟩)
  refine ⟨L₁,Positive.close (fun n => p (j n)) y,?_⟩
  intro q a
  have h := (a.hasDerivAt.tendsto_slope_zero.comp step_limit).comp i.tendsto_atTop
  exact tendsto_nhds_unique (show Tendsto (fun n => F (j n) q) atTop
    (𝓝 (deriv (fun t => D₁ t q) s)) from by
      simpa only [Function.comp_def,smul_eq_mul,inv_mul_eq_div,F,slopeAt] using h) (y q)

structure Rate (D₁ V₁ : ℝ → Field → ℝ) (B : ℝ) : Prop where
  positive : ∀ s,Positive B (V₁ s)
  derivative : ∀ q,∀ᵐ s ∂clockVol,deriv (fun t => D₁ t q) s=V₁ s q

theorem Cumulative.ac (b : 0≤B) (d : Cumulative B D₁) (q : Field) :
    AbsolutelyContinuousOnInterval (fun t => D₁ t q) 0 1 :=
  (d.lipschitz b q).lipschitzOnWith.absolutelyContinuousOnInterval

theorem Cumulative.rate (b : 0≤B) (d : Cumulative B D₁) :
    ∃ V₁ : ℝ → Field → ℝ,Rate D₁ V₁ B := by
  choose V₁ h y using d.density b
  refine ⟨V₁,h,fun q => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
    (μ:=volume) (s:=Ioc 0 1) (d.ac b q).ae_differentiableAt] with t j k
  apply y t q
  apply k
  rw [uIcc_of_le zero_le_one]
  exact Ioc_subset_Icc_self j
end Dissipation
end Material
end Recovery

end

/-! ## Recovering the derivative on arbitrary measurable time sets -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

variable {D₁ : ℝ → Field → ℝ} {L : ℕ → ℝ → Field → ℝ}

open Phase.Time Evolution.IntervalTests
variable {V₁ : ℝ → Field → ℝ}

theorem Rate.interval (b : 0≤B) (d : Cumulative B D₁) (r : Rate D₁ V₁ B) (q)
    (i : x∈Icc 0 1) :
    prim (fun s => V₁ s q) x=D₁ x q := by
  let f (t) := D₁ t q
  have l : AbsolutelyContinuousOnInterval f 0 x :=
    (d.lipschitz b q).lipschitzOnWith.absolutelyContinuousOnInterval
  have h : (∫ t in 0..x,deriv f t)=D₁ x q := by
    rw [l.integral_deriv_eq_sub,show f 0=0 from d.zero _,sub_zero]
  apply Eq.trans _ h
  rw [prim,intervalIntegral.integral_of_le i.1,intervalIntegral.integral_of_le i.1]
  apply integral_congr_ae
  have p : (deriv f)=ᵐ[volume.restrict (Ioc 0 x)] fun t => V₁ t q :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right i.2) le_rfl) (r.derivative q)
  exact p.symm

theorem Rate.sq (b : 0≤B) (d : Cumulative B D₁) (r : Rate D₁ V₁ B) (q) :
    Phase.Sq 1 (fun t => V₁ t q) := by
  have j : Integrable (fun t => V₁ t q) clockVol :=
    ((d.ac b q).intervalIntegrable_deriv.1).congr (r.derivative q)
  exact (square_bound ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr j)
    (C:=B*‖q‖) (Eventually.of_forall fun t => (r.positive t).bound q)).1

theorem Rate.sets (b : 0≤B) (d : Cumulative B D₁) (r : Rate D₁ V₁ B)
    (k : ∀ n s,Positive B (L n s)) (i : ∀ n q, Continuous fun t => L n t q)
    (a : ∀ t q,Tendsto (fun n => accrued (L n) t q) atTop (𝓝 (D₁ t q))) (q)
    {S : Set ℝ} (h : MeasurableSet S) :
    Tendsto (fun n => ∫ t in S,L n t q ∂clockVol) atTop (𝓝 (∫ t in S,V₁ t q ∂clockVol)) := by
  have y (n) := square_bound ((i n q).intervalIntegrable 0 1)
    (C:=B*‖q‖) (Eventually.of_forall fun t => (k n t).bound q)
  let g := S.indicator (fun _ => (1:ℝ))
  have u : Phase.Sq 1 g := by
    have v : IntervalIntegrable g volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ((integrable_const _).indicator h)
    apply (square_bound v (C:=1) _).1
    exact Eventually.of_forall fun x => by by_cases l : x∈S <;> simp [g,l]
  have z := r.sq b d q
  have v := weak_intervals (w:=embed 1 (fun t => V₁ t q)) (fun n => (y n).2) (by
    intro x j
    rw [integral_embed z j,r.interval b d q j]
    exact (a x q).congr' (Eventually.of_forall fun n => (integral_embed (y n).1 j).symm))
    (embed 1 g)
  have e (f : ℝ → ℝ) (k : Phase.Sq 1 f) :
      inner ℝ (embed 1 g) (embed 1 f)=∫ t in S,f t ∂clockVol := by
    rw [embed_product u k,←integral_indicator h]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by by_cases l : t∈S <;> simp [g,l]
  rw [e _ z] at v
  exact v.congr' (Eventually.of_forall fun n => e _ (y n).1)
end Dissipation
end Material
end Recovery

end

/-! ## One subsequence and one spatial loss for all continuous tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

variable {D₁ : ℝ → Field → ℝ} {L : ℕ → ℝ → Field → ℝ}

structure Distribution (u₁ : Batch ps c C) (τ m₁ : ℝ → ℝ) (ν : ℝ → Field → ℝ) : Prop where
  positive : ∀ t,Positive (T+M^2) (ν t)
  localize : ∀ q,Continuous q → LocalLimit u₁ q (fun t => ν t (field q))
  mass : ∀ᵐ t ∂clockVol,ν t 1=rateLoss T m₁ τ t

theorem identify {f g q : ℝ → ℝ} (a : LocalLimit u₁ q f) (b : LocalLimit u₁ q g) :
    f=ᵐ[clockVol] g := by
  have k (S) (i : MeasurableSet S) :
      (∫ t in S,f t ∂clockVol)=∫ t in S,g t ∂clockVol :=
    tendsto_nhds_unique (a.2 S i) (b.2 S i)
  filter_upwards [compare_local a.1 b.1 (fun S i => (k S i).le),
    compare_local b.1 a.1 (fun S i => (k S i).ge)] with t u v
  exact le_antisymm u v

theorem assemble (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (d : Cumulative (T+M^2) D₁)
    (g : ∀ t q,Tendsto (fun n => accrued (acting u₁ n) t q) atTop (𝓝 (D₁ t q))) :
    ∃ ν : ℝ → Field → ℝ, Distribution u₁ τ m₁ ν := by
  have b : 0≤T+M^2 := (ps 0).span_pos.le.trans (ps 0).span_up
  obtain ⟨ν,r⟩ := d.rate b
  have h (q) (i : Continuous q) : LocalLimit u₁ q (fun t => ν t (field q)) := by
    refine ⟨(r.sq b d (field q)).1.1,fun S y => ?_⟩
    have u := r.sets b d (acting_positive u₁) (acting_ct u₁) g (field q) y
    simpa only [acting_field u₁ _ _ i] using u
  refine ⟨ν,r.positive,h,?_⟩
  have y : field (fun _ => 1)=1 := by
    ext x
    exact field_eq continuousOn_const _
  have z := h (fun _ => 1) continuous_const
  rw [y] at z
  exact identify z v₁.total_limit

theorem distribution (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) :
    ∃ j : ℕ → ℕ, ∃ h : StrictMono j, ∃ ν : ℝ → Field → ℝ,
      Distribution (u₁.sub h.tendsto_atTop) τ m₁ ν := by
  have b : 0≤T+M^2 := (ps 0).span_pos.le.trans (ps 0).span_up
  obtain ⟨j,h,D₀,d,g⟩ :=
    Cumulative.extract b (fun n => accrued_inc (acting_positive u₁ n) (acting_ct u₁ n))
  exact ⟨j,h,assemble (v₁.subsequence h.tendsto_atTop) d g⟩
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.slope
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.lipschitz
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.step_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.step_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.density
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Cumulative.rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Rate.interval
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Rate.sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Rate.sets
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.identify
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.assemble
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.distribution
