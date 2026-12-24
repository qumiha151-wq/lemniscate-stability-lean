import Migration.Carrier.LowMass.ReferenceBalance

/-! # A fixed mean correction and the periodic flux operator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowMass

section
open LowHeight
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}

def offset (f : ℝ → ℂ) := -(∫ q in (0:ℝ)..2*π, f q) / (π:ℂ)
def balanced (f : ℝ → ℂ) (q : ℝ) := f q+si q^2*offset f
def primitive (f : ℝ → ℂ) (q : ℝ) := ∫ x in (π/2)..q, balanced f x

theorem sine_total : (∫ x in (0:ℝ)..2*π, si x^2) = (π:ℂ) := by
  simp only [si,←Complex.ofReal_pow,intervalIntegral.integral_ofReal,integral_sin_sq,
    sin_zero,sin_two_pi,zero_mul,sub_zero,zero_add]
  norm_num

theorem balanced_zero (h : Continuous f) :
    (∫ x in (0:ℝ)..2*π, balanced f x) = 0 := by
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  unfold balanced
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _)
    ((show Continuous (fun x => si x^2*offset f) from by unfold si; fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,sine_total,offset,mul_div_cancel₀ _ p,add_neg_cancel]

theorem offset_bound (v : ∀ q, ‖f q‖ ≤ A) : ‖offset f‖ ≤ 2*A := by
  have a := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*π) (fun q _ => v q)
  rw [offset,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    div_le_iff₀ pi_pos]
  rw [sub_zero,abs_of_pos (by positivity)] at a
  linarith

theorem balanced_bound (v : ∀ q, ‖f q‖ ≤ A) (q : ℝ) : ‖balanced f q‖ ≤ 3*A := by
  have j : ‖si q‖≤1 := by simpa only [si,Complex.norm_real,Real.norm_eq_abs] using abs_sin_le_one q
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow]
  have y := mul_le_of_le_one_left (norm_nonneg (offset f)) (pow_le_one₀ (norm_nonneg _) j (n:=2))
  linarith [v q,offset_bound v]

theorem balanced_cont (h : Continuous f) : Continuous (balanced f) := by
  unfold balanced si; fun_prop

theorem balanced_parity (p : Parity 1 f) : Parity 1 (balanced f) := by
  constructor <;> intro q <;> simp [balanced,si,p.per q,p.flip q]

end

/-! ## The bounded odd periodic primitive with reflection center at pi over two -/

section
open LowHeight
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}

theorem primitive_deriv (h : Continuous f) (q : ℝ) :
    HasDerivAt (primitive f) (balanced f q) q := by
  have a := balanced_cont h
  exact intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable _ _)
    a.aestronglyMeasurable.stronglyMeasurableAtFilter a.continuousAt

theorem primitive_parity (h : Continuous f) (p : Parity 1 f) :
    Parity (-1) (primitive f) := by
  have c := balanced_cont h
  have i := balanced_parity p
  constructor
  · intro q
    have y := i.per.intervalIntegral_add_eq q 0
    rw [zero_add,balanced_zero h] at y
    unfold primitive
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ q) (c.intervalIntegrable _ _),y,add_zero]
  intro q
  have e := intervalIntegral.integral_comp_sub_left (a:=π/2) (b:=q) (balanced f) π
  simp only [i.flip,one_mul,show π-π/2=π/2 by ring] at e
  unfold primitive
  rw [e,neg_one_mul,intervalIntegral.integral_symm]

theorem primitive_bound (h : Continuous f) (p : Parity 1 f) (v : ∀ q, ‖f q‖≤A)
    (q : ℝ) : ‖primitive f q‖ ≤ 24*A := by
  obtain ⟨x,⟨l,r⟩,e⟩ := (primitive_parity h p).per.exists_mem_Ico (by positivity) q (π/2)
  rw [e,primitive]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => balanced_bound v y)).trans
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  have a := (norm_nonneg _).trans (v 0)
  nlinarith [Real.pi_lt_four]

theorem offset_linear (h : Continuous f) (i : Continuous g) (a : ℂ) :
    offset (fun q => a*f q + g q) = a*offset f+offset g := by
  unfold offset
  rw [intervalIntegral.integral_add ((h.const_mul a).intervalIntegrable _ _) (i.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

theorem balanced_linear (h : Continuous f) (i : Continuous g) (a : ℂ) (q : ℝ) :
    balanced (fun q => a*f q + g q) q = a*balanced f q+balanced g q := by
  simp only [balanced,offset_linear h i]
  ring

theorem primitive_linear (h : Continuous f) (i : Continuous g) (a : ℂ) (q : ℝ) :
    primitive (fun q => a*f q + g q) q = a*primitive f q+primitive g q := by
  unfold primitive
  simp only [balanced_linear h i]
  rw [intervalIntegral.integral_add (((balanced_cont h).const_mul a).intervalIntegrable _ _)
    ((balanced_cont i).intervalIntegrable _ _),intervalIntegral.integral_const_mul]

end

/-! ## Lifting bounded parity preserving or reversing spatial maps to spectra -/

section
open LowHeight
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}

structure Spatial (σ τ : ℂ) (C : ℝ) (R₀ : (ℝ → ℂ) → ℝ → ℂ) : Prop where
  size : 0≤C
  cont : ∀ {f}, Continuous f → Continuous (R₀ f)
  flip : ∀ {f}, Continuous f → Parity σ f → Parity τ (R₀ f)
  linear : ∀ {f g}, Continuous f → Continuous g → ∀ (a : ℂ) (q : ℝ),
    R₀ (fun x => a*f x+g x) q=a*R₀ f q+R₀ g q
  norm : ∀ {A f}, Continuous f → Parity σ f → (∀ q, ‖f q‖≤A) → ∀ q, ‖R₀ f q‖≤C*A

def act (R₀ : (ℝ → ℂ) → ℝ → ℂ) (P : Source → ℝ → ℝ → ℂ) (u : Source) (η : ℝ) :=
  R₀ (P u η)

theorem at_line (h : Profile σ X K U) (η : ℝ) : Continuous (U η) :=
  h.joint.comp (continuous_const.prodMk continuous_id)

namespace Spatial

variable (r : Spatial σ τ C R₀)
include r

theorem difference (h : Continuous f) (i : Continuous g) (p : Parity σ f)
    (s : Parity σ g) (v : ∀ q, ‖f q-g q‖≤A) (q : ℝ) :
    ‖R₀ f q-R₀ g q‖≤C*A := by
  have j : Parity σ (fun x => f x-g x) :=
    ⟨p.per.sub s.per,fun x => by rw [p.flip,s.flip,mul_sub]⟩
  have y := r.norm (h.sub i) j v q
  have e := r.linear i h (-1) q
  simp only [neg_one_mul,neg_add_eq_sub] at e
  rwa [←e]

theorem joint (h : Profile σ X K U) :
    Continuous (Function.uncurry (fun η => R₀ (U η))) := by
  obtain ⟨F,c,e⟩ := section_family h.parity h.joint
  rw [continuous_iff_continuousAt]
  intro p
  let V (x : ℝ × ℝ) := C*‖F x.1-F p.1‖ + ‖R₀ (U p.1) x.2-R₀ (U p.1) p.2‖
  have y : Continuous V := by
    have z := r.cont (at_line h p.1)
    unfold V; fun_prop
  have m : Tendsto V (𝓝 p) (𝓝 0) := by
    have z : V p=0 := by simp [V]
    exact z ▸ y.tendsto p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun x => norm_nonneg _) _ m
  intro x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (R₀ (U p.1) x.2) _).trans
  apply add_le_add_left _ _
  apply r.difference (at_line h x.1) (at_line h p.1) (h.parity _) (h.parity _)
  intro q
  rw [←e,←e]
  exact (F x.1-F p.1).norm_coe_le_norm q

theorem lift (h : Channel σ X K P) : Channel τ X (C*K) (act R₀ P) := by
  refine ⟨mul_nonneg r.size h.size,fun u => ⟨r.joint (h.profile u),fun η =>
    r.flip (at_line (h.profile u) η) ((h.profile u).parity η),?_⟩,?_⟩
  · intro η q
    have j := h.profile u
    exact (r.norm (at_line j η) (j.parity η) (j.bound η) q).trans_eq (by ring)
  intro a u v η q
  unfold act
  rw [funext (h.map a u v η)]
  exact r.linear (at_line (h.profile u) η) (at_line (h.profile v) η) a q

end Spatial

end

/-! ## Mean correction, neutral mass and periodic current as bounded actions -/

section
open LowHeight
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}

def constantTerm (f : ℝ → ℂ) (_ : ℝ) := offset f

theorem constant_action : Spatial 1 1 2 constantTerm := by
  refine ⟨by norm_num,fun _ => continuous_const,fun _ _ => constant_even _,
    fun h i a _ => offset_linear h i a,fun _ _ v _ => offset_bound v⟩

theorem balanced_action : Spatial 1 1 3 balanced :=
  ⟨by norm_num,balanced_cont,fun _ => balanced_parity,balanced_linear,
    fun _ _ v => balanced_bound v⟩

theorem primitive_action : Spatial 1 (-1) 24 primitive :=
  ⟨by norm_num,fun h => continuous_iff_continuousAt.mpr fun q =>
    (primitive_deriv h q).continuousAt,primitive_parity,primitive_linear,primitive_bound⟩

theorem time_weight (n : 1≤N) (h : Channel σ (slow 0 k N) K P) :
    Channel σ (envelope k N) (cutoff N*K) (tick P) := by
  apply h.tick_bound (cutoff_pos n).le
  intro η
  simpa only [TimeAlgebra.weight,pow_zero,one_mul] using slow_time n 0 k η

theorem offset_value (P : Source → ℝ → ℝ → ℂ) (u : Source) (t q : ℝ) :
    invert (act constantTerm P u) t q=invert (act constantTerm P u) t 0 := rfl

theorem balanced_value (h : Channel 1 X K P) (i : Integrable X) (u : Source) (t q : ℝ) :
    invert (act balanced P u) t q =
      invert (P u) t q + si q^2*invert (act constantTerm P u) t 0 := by
  rw [←offset_value P u t q]
  unfold invert
  rw [←inverse_scale,←inverse_add ((h.trace i u).int q)
    ((((constant_action.lift h).trace i u).int q).const_mul _)]
  rfl

include b in
theorem correction_pair (h : Channel 1 (slow 0 k N) K P) (u : Source) (t q : ℝ) :
    let U := invert (tick (act primitive P) u)
    let V := invert (act balanced P u)
    let W := invert (tick (act balanced P) u)
    HasDerivAt (U t) (W t q) q ∧
    HasDerivAt (fun s => V s q) (W t q - 1/2*V t q) t := by
  have j := balanced_action.lift h
  have a := time_weight b.one (primitive_action.lift h)
  have g := time_weight b.one j
  have i := envelope_integrable (k:=k) b.n (by have := b.a; omega)
  refine ⟨spatial (a.trace i u).int (g.profile u) i ?_ t q,
    temporal j g (b.integral (by decide)) i u t q⟩
  intro η y
  exact (primitive_deriv (at_line (h.profile u) η) y).const_mul _

end

end LowMass

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowMass.sine_total
#print axioms MigrationGeometry.Carrier.LowMass.balanced_zero
#print axioms MigrationGeometry.Carrier.LowMass.offset_bound
#print axioms MigrationGeometry.Carrier.LowMass.balanced_bound
#print axioms MigrationGeometry.Carrier.LowMass.primitive_deriv
#print axioms MigrationGeometry.Carrier.LowMass.primitive_parity
#print axioms MigrationGeometry.Carrier.LowMass.primitive_bound
#print axioms MigrationGeometry.Carrier.LowMass.primitive_linear
#print axioms MigrationGeometry.Carrier.LowMass.Spatial.difference
#print axioms MigrationGeometry.Carrier.LowMass.Spatial.joint
#print axioms MigrationGeometry.Carrier.LowMass.Spatial.lift
#print axioms MigrationGeometry.Carrier.LowMass.constant_action
#print axioms MigrationGeometry.Carrier.LowMass.primitive_action
#print axioms MigrationGeometry.Carrier.LowMass.balanced_action
#print axioms MigrationGeometry.Carrier.LowMass.time_weight
#print axioms MigrationGeometry.Carrier.LowMass.balanced_value
#print axioms MigrationGeometry.Carrier.LowMass.correction_pair
