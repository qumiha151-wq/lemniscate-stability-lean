import LengthGrowth.LongChords.ZeroTruncation

/-! # Control of the regular velocity pairing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def direction (P₁ P₂ : ℝ → ℝ) (x) := Planar.rad P₁ P₂ x*deriv P₁ x

def combined (k d m : ℝ) (f g P₁ P₂ : ℝ → ℝ) (r x) :=
  panel k d m f g r x*direction P₁ P₂ x

theorem direction_int : Integrable (direction P₁ P₂) sliceVol := by
  apply w₀.ax.intervalIntegrable_deriv.1.bdd_mul w₀.radius_ct.aestronglyMeasurable (c:=M)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (rad_nn ..)]
    exact w₀.top x

omit w₀ in
theorem direct_bound (i : 0<δ) (P₁ P₂ x t) :
    |t*direction P₁ P₂ x|≤δ*(amplitude P₁ P₂ x^3*t^2)+smallDensity P₁ P₂ x/δ := by
  have u := amp_nn P₁ P₂ x
  rw [direction,abs_mul,abs_mul,abs_of_nonneg (rad_nn ..),←amp_sq,smallDensity,gradient,N,
    ←sub_le_iff_le_add',le_div_iff₀ i]
  have v := mul_nonneg u (sq_nonneg (δ*amplitude P₁ P₂ x*|t|-|deriv P₁ x|))
  rw [sub_sq,mul_pow _ (|t|),sq_abs,sq_abs] at v
  linarith only [v,mul_nonneg u (sq_nonneg (deriv P₂ x)),
    mul_nonneg (mul_nonneg (abs_nonneg t) (mul_nonneg (sq_nonneg (amplitude P₁ P₂ x))
      (abs_nonneg (deriv P₁ x)))) i.le]

theorem tame (l : 0<k) (e : 0<d) :
    Tame (combined k d m f g P₁ P₂) (normPanel k d m f g P₁ P₂)
      (smallDensity P₁ P₂) (8*windowK M k d*total (smallDensity P₁ P₂)) := by
  refine ⟨w₀.finite,?_,fun _ _ _ => mul_nonneg (pow_nonneg (amp_nn ..) _)
    (sq_nonneg _),?_,fun _ _ _ i _ => direct_bound i ..⟩
  · exact fun _ p => (panel_m l e w₀.mf w₀.mg p _).mul
      (w₀.radius_ct.measurable.mul (measurable_deriv P₁))
  intro r p
  simpa only [total,intervalIntegral.integral_of_le zero_le_one] using w₀.panel_bound l e p

end Fiber
end Cap

end

/-! ## Reordering scales and space for the regular pairing -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

omit w₀ in
theorem with_panel (l : 0<k) (e : 0<d) (p : 0<r)
    (u : Measurable f) (v : Measurable g) (j : Integrable V sliceVol) (m) :
    IntervalIntegrable (fun h => pair (testFn k d m h f g) V/h) volume r (2*r) ∧
    logInt r (2*r) (fun h => pair (testFn k d m h f g) V)=pair (panel k d m f g r) V := by
  let S := volume.restrict (Ioc r (2*r))
  let F (x h : ℝ) := sample k d m f g x h*V x
  have t : Integrable (Function.uncurry F) (sliceVol.prod S) := by
    apply (j.comp_fst S).bdd_mul (sample_m l e u v m).aestronglyMeasurable
      (c:=(1/k/d+1/k/d)/r^2)
    have a : ∀ᵐ z ∂sliceVol.prod S,z.2∈Ioc r (2*r) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [a] with z i
    rw [Real.norm_eq_abs]; exact sample_range l e p i.1.le _ _ _ _
  have b (h) : pair (testFn k d m h f g) V/h=∫ x,F x h ∂sliceVol := by
    rw [pair,←intervalIntegral.integral_div,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold F sample;ring
  have w (x) : panel k d m f g r x*V x=∫ h,F x h ∂S := by
    rw [panel,←intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le (octave p).ord]
  simp only [logInt,intervalIntegrable_iff_integrableOn_Ioc_of_le (octave p).ord,
    intervalIntegral.integral_of_le (octave p).ord,b]
  refine ⟨t.integral_prod_right,?_⟩
  rw [pair,intervalIntegral.integral_of_le zero_le_one]
  simp only [w]
  exact (integral_integral_swap t).symm

theorem pair_panel (l : 0<k) (e : 0<d) (p : 0<r) (u : ℝ) :
    IntervalIntegrable (fun h => pair (testFn k d m h f g)
      (fun x => u*direction P₁ P₂ x)/h) volume r (2*r) ∧
    logInt r (2*r) (fun h => pair (testFn k d m h f g) (fun x => u*direction P₁ P₂ x))=
      u*total (combined k d m f g P₁ P₂ r) := by
  obtain ⟨j,w⟩ := with_panel l e p w₀.mf w₀.mg (w₀.direction_int.const_mul u) m
  refine ⟨j,w.trans ?_⟩
  rw [←total_scale]
  apply intervalIntegral.integral_congr
  intro x _
  unfold combined
  ring

end Fiber
end Cap

end

/-! ## Both coordinates and a scale-independent time bound -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

namespace Fiber
variable (w₀ : Fiber m M f g P₁ P₂)
include w₀

def response (k d m α : ℝ) (f g P₁ P₂ : ℝ → ℝ) (h) :=
  workAt k d m h f g (fun x => α*direction P₁ P₂ x) (fun x => α*direction P₂ P₁ x)

theorem response_eq (l : 0<k) (e : 0<d) (p : 0<r) (α) :
    logInt r (2*r) (response k d m α f g P₁ P₂)=
    α*(total (combined k d m f g P₁ P₂ r)+total (combined k d m g f P₂ P₁ r)) := by
  obtain ⟨a,b⟩ := w₀.pair_panel l e p α
  obtain ⟨u,v⟩ := w₀.flip.pair_panel l e p α
  simp only [response,workAt,logInt,add_div,intervalIntegral.integral_add a u]
  rw [mul_add,←b,←v]
  rfl

def responseK (M k d : ℝ) := 2*(8*windowK M k d+1)

omit w₀ in
theorem response_nonneg (M k d) : 0≤responseK M k d := by
  have j := window_nn M k d
  unfold responseK
  positivity

theorem response_bound (l : 0<k) (e : 0<d) (p : 0<r) (α) :
    |logInt r (2*r) (response k d m α f g P₁ P₂)|≤
      |α| *(responseK M k d*total (smallDensity P₁ P₂)) := by
  have u := (w₀.tame l e).cap p
  have v := (w₀.flip.tame l e).cap p
  rw [flipSmall P₂ P₁] at v
  rw [w₀.response_eq l e p,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le ..).trans
  unfold responseK
  linarith only [u,v]

end Fiber
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.tame
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.pair_panel
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.response_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Fiber.response_bound
