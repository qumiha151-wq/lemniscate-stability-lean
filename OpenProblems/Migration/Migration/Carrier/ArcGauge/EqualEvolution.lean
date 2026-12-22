import Migration.Carrier.ArcGauge.IntrinsicTransport

/-! # The arclength equation on the entire closed slab -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

theorem speed_cycle (c : Function.Periodic γ (2*π)) :
    Function.Periodic (Flow.speed γ) (2*π) :=
  fun x => congrArg norm (cyclic_d c x)

theorem arc_cycle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (c : Function.Periodic γ (2*π)) (d : Function.Periodic f (2*π)) :
    Function.Periodic (Flow.arcDerivative γ f) (2*π) := by
  intro x
  rw [Flow.arcDerivative,speed_cycle c,cyclic_d d]
  rfl

theorem tangent_cycle (c : Function.Periodic γ (2*π)) :
    Function.Periodic (Flow.tangent γ) (2*π) :=
  arc_cycle c c

theorem bend_cycle (c : Function.Periodic γ (2*π)) :
    Function.Periodic (Flow.curvature γ) (2*π) := by
  intro x
  rw [Flow.curvature,tangent_cycle c,cyclic_d (tangent_cycle c),speed_cycle c]
  rfl

theorem normalSpeed_cycle (c : Function.Periodic γ (2*π)) (κ : ℝ) :
    Function.Periodic (normalSpeed κ γ) (2*π) := by
  have u : Function.Periodic (Flow.curvatureSecond γ) (2*π) :=
    arc_cycle c (arc_cycle c (bend_cycle c))
  intro x
  rw [normalSpeed,Flow.force,u,bend_cycle c]
  rfl

variable (d : Immersion a b X) (h : t ∈ Icc a b) (κ : ℝ)
include d h

theorem work_integrand :
    Continuous (fun y => density κ (X t) y * Flow.speed (X t) y) :=
  ((at_slice (f:=fun t => Flow.curvature (X t)) d.bend h).mul (at_slice (f:=fun t => normalSpeed κ (X t)) (d.normalSpeed_cont κ) h)).mul
    (at_slice (speed_cont d) h)

theorem work_shift (x : ℝ) :
    workTo κ (X t) (x+2*π) = workTo κ (X t) x + workTo κ (X t) (2*π) := by
  have c := d.closed t h
  have p : Function.Periodic (fun y => density κ (X t) y * Flow.speed (X t) y) (2*π) := by
    intro y
    dsimp only
    rw [density,bend_cycle c,normalSpeed_cycle c,speed_cycle c]
    rfl
  have m := work_integrand d h κ
  rw [workTo,← intervalIntegral.integral_add_adjacent_intervals
    (m.intervalIntegrable 0 x) (m.intervalIntegrable x (x+2*π)),
    p.intervalIntegral_add_eq x 0,zero_add]
  rfl

theorem flux_cycle : Function.Periodic (tangentFlux κ (X t)) (2*π) := by
  intro x
  rw [tangentFlux,tangentFlux,work_shift d h,coord_shift d h,add_mul,
    dilationRate,mul_div_cancel₀ _ cycle_pos.ne']
  ring

theorem flux_lift_cycle :
    Function.Periodic (fun y => tangentFlux κ (X t) (point X t y)) (2*π) := by
  intro y
  dsimp only
  rw [point_shift d h,flux_cycle d h]

end

/-! ## Change of variables for normal work and length -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable (d : Immersion a b X) (h : t ∈ Icc a b) (r : ℝ)
include d h

theorem select_length (x : ℝ) :
    lengthTo (select (X t) r) x = x * stretch (X t) := by
  simp only [lengthTo,select_speed d h,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]

theorem select_stretch :
    stretch (select (X t) r) = stretch (X t) := by
  rw [stretch,select_length d h,mul_div_cancel_left₀ _ cycle_pos.ne']

theorem select_coord :
    coordinate (select (X t) r) = id := by
  funext x
  rw [coordinate,select_stretch d h,select_length d h,
    mul_div_cancel_right₀ _ (stretch_pos d h).ne']
  rfl

theorem select_label :
    label (select (X t) r) = id := by
  rw [label,select_coord d h]
  exact funext fun x => Function.leftInverse_invFun Function.injective_id x

theorem select_density (κ x : ℝ) :
    density κ (select (X t) r) x = density κ (X t) (parameter (X t) r x) := by
  rw [density,pull_bend d h,pull_speed d h]
  rfl

theorem select_work (κ x : ℝ) :
    workTo κ (select (X t) r) x =
      workTo κ (X t) (parameter (X t) r x) - workTo κ (X t) (parameter (X t) r 0) := by
  have c : Continuous (density κ (X t)) :=
    (at_slice (f:=fun s => Flow.curvature (X s)) d.bend h).mul
      (at_slice (f:=fun s => normalSpeed κ (X s)) (d.normalSpeed_cont κ) h)
  have p : Continuous (parameter (X t) r) :=
    continuous_iff_continuousAt.mpr fun y => (parameter_d d h r y).continuousAt
  simp only [workTo,select_density d h,select_speed d h]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=workTo κ (X t) ∘ parameter (X t) r) ?_
    (((c.comp p).mul continuous_const).intervalIntegrable 0 x)
  intro y _
  have g := ((work_integrand d h κ).integral_hasStrictDerivAt (0:ℝ)
    (parameter (X t) r y)).hasDerivAt
  apply (g.comp y (parameter_d d h r y)).congr_deriv
  have n : Flow.speed (X t) (parameter (X t) r y) ≠ 0 :=
    norm_ne_zero_iff.mpr (d.speed _ h _)
  rw [inv_div,mul_assoc,mul_div_cancel₀ _ n]

theorem select_dilation (κ : ℝ) :
    dilationRate κ (select (X t) r) = dilationRate κ (X t) := by
  have p : parameter (X t) r (2*π) = parameter (X t) r 0 + 2*π := by
    rw [parameter,parameter,add_comm (2*π),zero_add]
    exact point_shift d h r
  rw [dilationRate,select_work d h,p,work_shift d h,add_sub_cancel_left]
  rfl

theorem select_flux (κ x : ℝ) :
    tangentFlux κ (select (X t) r) x =
      tangentFlux κ (X t) (parameter (X t) r x) -
        tangentFlux κ (X t) (parameter (X t) r 0) := by
  have p (y : ℝ) : coordinate (X t) (parameter (X t) r y) = y + r := coord_label d h _
  simp only [tangentFlux,select_work d h,select_coord d h,select_dilation d h,p,id_eq]
  ring

end

/-! ## A velocity independent of the initial parametrization -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable (d : Immersion a b X) (h : t ∈ Icc a b) (r : ℝ)
include d h

omit d h in
theorem mean_move {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f (2*π))
    (r m : ℝ) :
    (∫ y in (0:ℝ)..2*π, f (y+r)-m) / (2*π) =
      (∫ y in (0:ℝ)..2*π, f y) / (2*π) - m := by
  rw [intervalIntegral.integral_sub (f:=fun y => f (y+r))
    ((c.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (2*π))
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,sub_div,mul_div_cancel_left₀ _ cycle_pos.ne']
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
    p.intervalIntegral_add_eq r 0,zero_add]

theorem select_mean (κ : ℝ) :
    fluxMean κ (select (X t) r) =
      fluxMean κ (X t) - tangentFlux κ (X t) (parameter (X t) r 0) := by
  have v : Continuous (fun y => tangentFlux κ (X t) (point X t y)) :=
    (at_slice (flux_cont d κ) h).comp (at_slice (point_cont d) h)
  simp only [fluxMean,select_label d h,id_eq,select_flux d h]
  exact mean_move v (flux_lift_cycle d h κ) r _

theorem select_vector (κ x : ℝ) :
    balancedVelocity κ (select (X t) r) x =
      balancedVelocity κ (X t) (parameter (X t) r x) := by
  simp only [balancedVelocity,Flow.normal,pull_speed d h,select_flux d h,select_mean d h,
    select_tangent d h,Function.comp_apply,sub_sub_sub_cancel_right]

end

/-! ## The closed evolution equation in arclength coordinates -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

/-- Evolution in normalized arclength with zero mean tangential speed. -/
structure EqualFlow (a b κ : ℝ) (X : ℝ → ℝ → ℂ) : Prop extends Immersion a b X where
  scale : ∀ t ∈ Icc a b, ∀ x, Flow.speed (X t) x = stretch (X t)
  time : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => X s x)
    (balancedVelocity κ (X t) x) (Icc a b) t
  length : LengthLaw a b κ X

variable {w : ℝ → ℝ}

theorem equal_flow (d : Immersion a b X) (v : Continuous w) (k : Governs X κ a b w)
    (p : LengthLaw a b κ X) : EqualFlow a b κ (transport X w) := by
  refine ⟨transport_immersion d v,?_,?_,?_⟩
  · intro t h x
    rw [transport,select_speed d h,select_stretch d h]
  · intro t h x
    rw [show balancedVelocity κ (transport X w t) x =
      balancedVelocity κ (X t) (parameter (X t) (w t) x) from select_vector d h _ _ _]
    exact k t h x
  intro t h
  have e (s) (u : s ∈ Icc a b) : stretch (transport X w s) = stretch (X s) :=
    select_stretch d u _
  rw [show dilationRate κ (transport X w t) = dilationRate κ (X t) from select_dilation d h _ κ]
  exact (p t h).congr e (e t h)

theorem equal_segment (d : Segment a b κ X) (p : a < b) :
    ∃ w, w a = 0 ∧ Continuous w ∧ EqualFlow a b κ (transport X w) := by
  obtain ⟨w,v,h,k⟩ := phase_choice d p 0
  exact ⟨w,h,v,equal_flow d.immersion v k (length_law d p)⟩

theorem equal_across (d : Across a c b 0 X) :
    ∃ w, w a = 0 ∧ Continuous w ∧ EqualFlow a b 0 (transport X w) := by
  obtain ⟨w,v,h,k⟩ := global_phase d 0
  exact ⟨w,h,v,equal_flow d.immersion v k (full_length d)⟩

theorem EqualFlow.velocity (d : EqualFlow a b κ X) :
    Continuous (family a b fun t => balancedVelocity κ (X t)) :=
  balanced_cont d.toImmersion κ

theorem EqualFlow.full (d : EqualFlow a b κ X) (h : t ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun s => X s x) (balancedVelocity κ (X t) x) t :=
  (d.time t (Ioo_subset_Icc_self h) x).hasDerivAt (Icc_mem_nhds h.1 h.2)

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.flux_cycle
#print axioms MigrationGeometry.Carrier.ArcGauge.select_stretch
#print axioms MigrationGeometry.Carrier.ArcGauge.select_work
#print axioms MigrationGeometry.Carrier.ArcGauge.select_flux
#print axioms MigrationGeometry.Carrier.ArcGauge.select_mean
#print axioms MigrationGeometry.Carrier.ArcGauge.select_vector
#print axioms MigrationGeometry.Carrier.ArcGauge.equal_across
#print axioms MigrationGeometry.Carrier.ArcGauge.equal_segment
