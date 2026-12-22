import Migration.Carrier.Comparison.UniformRemainders

/-! # Error control for the actual long-period motion and all derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

def reference (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) : Sequence := fun N t x =>
  (((N:ℝ)*drift:ℝ):ℂ) * γ ((N:ℝ)⁻¹*x) + along (ripple γ Z) N t x

theorem reference_zero (Y : ℝ → ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (N : ℤ) (U : ℝ → ℂ) :
    Terminal.placement Y N (Z 0) U = reference (Y 0) Z N 0 + U := by
  funext x
  simp only [Terminal.placement,reference,ripple,along,observe,clock,axis,div_eq_inv_mul,
    mul_zero,Pi.add_apply,da]

theorem slow_wrap (n : 0 < N) (x : ℝ) :
    (N:ℝ)⁻¹*(x+N*(2*π)) = (N:ℝ)⁻¹*x+2*π := by
  rw [mul_add,inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]

theorem Smooth.period {f : Site → ℂ} (l : Smooth f) (n : 0 < N) (t : ℝ) :
    Function.Periodic (Comparison.along f N t) ((N:ℝ)*(2*π)) := by
  intro x
  have a : Function.Periodic (fun y => f (t,(N:ℝ)⁻¹*x,y)) (2*π) :=
    fun y => by simpa [fx] using l.fast (t,(N:ℝ)⁻¹*x,y)
  have b (y : ℝ) : f (t,(N:ℝ)⁻¹*x+2*π,y) = f (t,(N:ℝ)⁻¹*x,y) := by
    simpa [fy] using l.slow (t,(N:ℝ)⁻¹*x,y)
  unfold Comparison.along observe
  rw [slow_wrap n,b]
  exact a.int_mul N x

include h w
theorem reference_closed (n : 0 < N) (t : ℝ) :
    Function.Periodic (reference γ Z N t) ((N:ℝ)*(2*π)) := by
  intro x
  rw [reference,reference,slow_wrap n,h.cyclic,(ripple_smooth h w).period n]

theorem reference_speed (n : 0 < N) (l : 0 ≤ t) (x : ℝ) :
    HasDerivAt (reference γ Z N t)
      (localSlope γ Z (observe N t x) +
        (((N:ℝ)⁻¹:ℝ):ℂ)*diff dy (ripple γ Z) (observe N t x)) x := by
  have d := ((h.regular.differentiable (by simp) ((N:ℝ)⁻¹*x)).hasDerivAt.scomp x
    ((hasDerivAt_id' x).const_mul (N:ℝ)⁻¹)).const_mul (((N:ℝ)*drift:ℝ):ℂ)
  refine (d.add ((ripple_smooth h w).in_long l (N:ℝ)⁻¹ x)).congr_deriv ?_
  simp only [localSlope,axis,observe,mul_one,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,← add_assoc]
  congr 2
  have hN : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n.ne'
  field_simp

theorem reference_slope : Approximates (next (reference γ Z)) (localSlope γ Z) := by
  refine ⟨slope_smooth h w,_,((ripple_smooth h w).diff dy).along,?_⟩
  intro N n t u x
  exact (reference_speed h w n u x).deriv

theorem reference_time (N : ℤ) (l : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s => reference γ Z N s x) (diff ds (ripple γ Z) (observe N t x)) t :=
  ((ripple_smooth h w).in_t l ((N:ℝ)⁻¹*x) x).const_add _

theorem reference_regular (n : 0 < N) (l : 0 ≤ t) :
    ContDiff ℝ ∞ (reference γ Z N t) :=
  contDiff_infty_iff_deriv.mpr
    ⟨fun x => (reference_speed h w n l x).differentiableAt,
      (reference_slope h w).uniform.spatial n l⟩

end

/-! ## Propagation of the error to every spatial derivative and exact time differentiation -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


theorem exact_profile {f : Site → ℂ} {A : Sequence} (d : Smooth f)
    (e : ∀ {N : ℤ}, 0 < N → ∀ {t : ℝ}, 0 ≤ t → ∀ x, A N t x = f (observe N t x)) :
    Approximates A f := by
  refine ⟨d,0,fun _ _ => ⟨0,le_rfl,fun {_ _} _ {N} _ =>
    Wiener.Bound.zero N _ _⟩,?_⟩
  intro N n t l x
  simpa [along] using e n l x

include h w
theorem reference_higher (k : ℕ) :
    Approximates (fun N t => iteratedDeriv (k+1) (reference γ Z N t))
      ((diff dx)^[k] (localSlope γ Z)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply,zero_add,iteratedDeriv_one]
    exact reference_slope h w
  | succ k ih =>
    simp only [Function.iterate_succ_apply' (diff dx) k,iteratedDeriv_succ (n:=k+1)]
    exact ih.derivative

theorem reference_immersed (S : ℝ) : ∃ m, 0 < m ∧
    ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S, ∀ x, m ≤ ‖deriv (reference γ Z N t) x‖ := by
  obtain ⟨m,p,v⟩ := frozen_speed h w S
  exact ⟨m/2,half_pos p,(reference_slope h w).positive p v⟩

theorem reference_jet (i : Fin 5) :
    Approximates (fun N t x => Orbit.component i (raw (reference γ Z N) t x))
      (fun q => Orbit.component i (localData γ Z q)) := by
  have d := reference_slope h w
  fin_cases i
  · exact d
  · exact d.derivative
  · exact d.derivative.derivative
  · exact d.derivative.derivative.derivative
  · exact exact_profile ((ripple_smooth h w).diff ds)
      (fun {N} _ {_} l x => (reference_time h w N l x).deriv)

end

/-! ## One bound for the entire physical jet including the velocity -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


def jetGap (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (N : ℤ) (i : Fin 5) : Wiener.Field t₀ t₁ :=
  fun p => Orbit.component i (raw (reference γ Z N) p.1 p.2 -
    localData γ Z (observe N p.1 p.2))

include h w
theorem jet_error (S : ℝ) (j : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ {t₀ t₁ : ℝ}, Icc t₀ t₁ ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      ∀ i, Cap N j (jetGap (t₀:=t₀) (t₁:=t₁) γ Z N i) (M*(N:ℝ)⁻¹) := by
  choose C l d using fun i => (reference_jet h w i).error S j
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => l i),?_⟩
  intro a b p N n i
  have u := d i p n
  have c : C i ≤ ∑ i, C i :=
    Finset.single_le_sum (fun i _ => l i) (Finset.mem_univ i)
  have gap : jetGap (t₀:=a) (t₁:=b) γ Z N i =
      fieldOf (fun N t x => Orbit.component i (raw (reference γ Z N) t x)) N -
        readAt (fun q => Orbit.component i (localData γ Z q)) N :=
    funext fun y => map_sub (Orbit.component i) _ _
  rw [gap]
  exact u.enlarge (mul_le_mul_of_nonneg_right c (by positivity))

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.reference_zero
#print axioms MigrationGeometry.Carrier.Comparison.reference_closed
#print axioms MigrationGeometry.Carrier.Comparison.reference_slope
#print axioms MigrationGeometry.Carrier.Comparison.reference_time
#print axioms MigrationGeometry.Carrier.Comparison.reference_higher
#print axioms MigrationGeometry.Carrier.Comparison.reference_immersed
#print axioms MigrationGeometry.Carrier.Comparison.reference_jet
#print axioms MigrationGeometry.Carrier.Comparison.jet_error
