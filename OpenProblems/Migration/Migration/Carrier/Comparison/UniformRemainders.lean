import Migration.Carrier.Comparison.UniformGauge

/-! # Differentiating inverse-period error bounds on every compact physical slab -/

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

variable {f : Site → ℂ}

abbrev Sequence := ℤ → ℝ → ℝ → ℂ

def fieldOf (A : Sequence) (N : ℤ) : Field t₀ t₁ :=
  fun y => A N y.1 y.2

def along (f : Site → ℂ) : Sequence :=
  fun N t x => f (observe N t x)

def next (A : Sequence) : Sequence := fun N t => deriv (A N t)

/-- A bound at each prescribed Fourier order on all subintervals of every compact slab. -/
def Uniform (A : Sequence) : Prop :=
  ∀ S : ℝ, ∀ j : ℕ, ∃ M, 0 ≤ M ∧
    ∀ {t₀ t₁ : ℝ}, Icc t₀ t₁ ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      Cap N j (fieldOf (t₀:=t₀) (t₁:=t₁) A N) M

variable {A B : Sequence} (u : Uniform A)
include u

theorem Uniform.next : Uniform (next A) := by
  intro S j
  obtain ⟨M,l,h⟩ := u S (j+1)
  refine ⟨M,l,?_⟩
  intro a b k N n
  obtain ⟨v,d,w⟩ := Terminal.slice_step (h k n)
  have m : fieldOf (t₀:=a) (t₁:=b) (Comparison.next A) N = v :=
    funext fun y => (w y.1 y.2).deriv
  rw [m]
  exact d

theorem Uniform.spatial (n : 0 < N) (l : 0 ≤ t) : ContDiff ℝ ∞ (A N t) := by
  apply contDiff_infty.mpr
  intro j
  obtain ⟨_,_,d⟩ := u t j
  exact (Terminal.cap_spatial (d (Subset.rfl : Icc 0 t ⊆ Icc 0 t) n)
    ⟨t,right_mem_Icc.mpr l⟩).smooth

theorem Uniform.add (v : Uniform B) : Uniform (A+B) := by
  intro S j
  obtain ⟨M,h,w⟩ := u S j
  obtain ⟨K,l,r⟩ := v S j
  exact ⟨M+K,add_nonneg h l,fun {_ _} p {_} n => (w p n).add (r p n)⟩

theorem Uniform.mul (v : Uniform B) : Uniform (A*B) := by
  intro S j
  obtain ⟨M,h,w⟩ := u S j
  obtain ⟨K,l,r⟩ := v S j
  exact ⟨M*K,mul_nonneg h l,fun {_ _} p {_} n => (w p n).mul (r p n)⟩

theorem Uniform.pointwise (S : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S, ∀ x, ‖A N t x‖ ≤ M := by
  obtain ⟨M,h,w⟩ := u S 0
  exact ⟨M,h,fun n t b x => (w (Subset.rfl : Icc 0 S ⊆ Icc 0 S) n).point (⟨t,b⟩,x)⟩

omit u
theorem Smooth.along (d : Smooth f) : Uniform (along f) :=
  fun S j => d.uniform S j

end

/-! ## Each physical derivative preserves the inverse-period gain -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

variable {f : Site → ℂ}
variable {A B : Sequence}

/-- Every derivative may be measured at any fixed Fourier order. -/
structure Approximates (A : Sequence) (f : Site → ℂ) : Prop where
  regular : Smooth f
  rest : ∃ R : Sequence, Uniform R ∧ ∀ {N}, 0 < N → ∀ {t}, 0 ≤ t → ∀ x,
    A N t x = along f N t x + (((N:ℝ)⁻¹:ℝ):ℂ) * R N t x

variable (u : Approximates A f)
include u
theorem Approximates.derivative :
    Approximates (next A) (diff dx f) := by
  obtain ⟨R,r,e⟩ := u.rest
  refine ⟨u.regular.diff dx,along (diff dy f) + next R,
    (u.regular.diff dy).along.add r.next,?_⟩
  intro N n t p x
  have a := u.regular.in_long p (N:ℝ)⁻¹ x
  have b := ((r.spatial n p).differentiable (by simp) x).hasDerivAt
  have z := a.add (b.const_mul (((N:ℝ)⁻¹:ℝ):ℂ))
  rw [next,show A N t = along f N t + (fun y => (((N:ℝ)⁻¹:ℝ):ℂ)*R N t y)
    from funext (e n p)]
  rw [show along f N t = (fun y => f (t,(N:ℝ)⁻¹*y,y)) from rfl,z.deriv]
  simp only [Pi.add_apply,along,observe,next,mul_add,add_assoc]

theorem Approximates.error (S : ℝ) (j : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ {t₀ t₁ : ℝ}, Icc t₀ t₁ ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      Cap N j (fieldOf (t₀:=t₀) (t₁:=t₁) A N - readAt f N) (M*(N:ℝ)⁻¹) := by
  obtain ⟨R,r,e⟩ := u.rest
  obtain ⟨M,v,h⟩ := r S j
  refine ⟨M,v,?_⟩
  intro a b k N n
  have m : fieldOf (t₀:=a) (t₁:=b) A N - readAt f N =
      (((N:ℝ)⁻¹:ℝ):ℂ) • fieldOf R N := by
    funext y
    rw [Pi.sub_apply,fieldOf,e n (k y.1.property).1]
    change along f N y.1 y.2 + _ - along f N y.1 y.2 = _
    rw [add_sub_cancel_left]
    rfl
  rw [m]
  have t := (h k n).smul (((N:ℝ)⁻¹:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_comm] at t
  exact t

theorem Approximates.uniform : Uniform A := by
  intro S j
  obtain ⟨M,v,h⟩ := u.error S j
  obtain ⟨K,l,g⟩ := u.regular.uniform S j
  refine ⟨M+K,add_nonneg v l,?_⟩
  intro a b k N n
  have t := (h k n).add (g k n)
  rw [sub_add_cancel] at t
  exact t.enlarge (add_le_add_left (mul_le_of_le_one_right v (Orbit.unit_e n)) _)

end

/-! ## Pointwise estimates for all orders and persistence of a positive lower bound -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

variable {f : Site → ℂ}
variable {A B : Sequence}
variable (u : Approximates A f)

include u

theorem Approximates.spatial_error (S : ℝ) (j : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S,
      Terminal.Spatial j (A N t - along f N t) (M*(N:ℝ)⁻¹) := by
  obtain ⟨M,l,v⟩ := u.error S j
  exact ⟨M,l,fun n t p => Terminal.cap_spatial
    (v (Subset.rfl : Icc 0 S ⊆ Icc 0 S) n) ⟨t,p⟩⟩

theorem Approximates.pointwise (S : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S, ∀ x,
      ‖A N t x - f (observe N t x)‖ ≤ M*(N:ℝ)⁻¹ := by
  obtain ⟨M,l,v⟩ := u.error S 0
  exact ⟨M,l,fun n t p x =>
    (v (Subset.rfl : Icc 0 S ⊆ Icc 0 S) n).point (⟨t,p⟩,x)⟩

theorem Approximates.positive {m : ℝ} (k : 0 < m)
    (d : ∀ q : Site, q.1 ∈ Icc 0 S → m ≤ ‖f q‖) :
    ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S, ∀ x, m/2 ≤ ‖A N t x‖ := by
  obtain ⟨C,_,v⟩ := u.pointwise S
  filter_upwards [eventually_gt_atTop (0:ℤ),Orbit.eventually_small C k] with N n l t p x
  have a : ‖f (observe N t x)‖ - ‖A N t x‖ ≤ C*(N:ℝ)⁻¹ := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [norm_sub_rev]
    exact v n t p x
  linarith [d (observe N t x) p]

theorem Approximates.spatial (S : ℝ) (j : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S,
      Terminal.Spatial j (A N t) M := by
  obtain ⟨M,l,v⟩ := u.uniform S j
  exact ⟨M,l,fun n t p => Terminal.cap_spatial
    (v (Subset.rfl : Icc 0 S ⊆ Icc 0 S) n) ⟨t,p⟩⟩

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.Uniform.next
#print axioms MigrationGeometry.Carrier.Comparison.Uniform.spatial
#print axioms MigrationGeometry.Carrier.Comparison.Uniform.pointwise
#print axioms MigrationGeometry.Carrier.Comparison.Approximates.derivative
#print axioms MigrationGeometry.Carrier.Comparison.Approximates.error
#print axioms MigrationGeometry.Carrier.Comparison.Approximates.uniform
#print axioms MigrationGeometry.Carrier.Comparison.Approximates.positive
#print axioms MigrationGeometry.Carrier.Comparison.Approximates.spatial_error
