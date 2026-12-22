import Migration.Carrier.Comparison.AbsoluteSpeed

/-! # Normal defects in weighted Fourier norms and Hölder norms -/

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


variable {A B D E : Sequence} {f : Site → ℂ}

variable {P Q : Arrays}

variable (p₀ : Prepared γ Z S j P)

def physicalError (A : Sequence) : Sequence := fun N t x => normalDefect (A N) t x

include h w
theorem speed_smooth :
    Smooth (fun q => (‖localSlope γ Z q‖:ℂ)) :=
  (slope_smooth h w).comp (k:=fun z => (‖z‖:ℂ)) (fun p b =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_id.norm ℝ
      (localSlope_ne h w (q:=p) b)))

theorem Prepared.absolute_speed (r : Prepared γ Z S j P) :
    Tracks S j (magnitude (entry P 0)) (magnitude (entry (template γ Z) 0)) :=
  (r 0).magnitude_bound (reciprocal_smooth h w).along (speed_smooth h w).along
    (fun {N} _ t l x => localSlope_ne h w (q:=observe N t x) l.1)

theorem Prepared.normal (r : Prepared γ Z S j (measure A))
    (c : ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S, ContDiff ℝ 4 (A N t)) :
    Small S j (physicalError A) := by
  obtain ⟨m,p,d⟩ := r.immersed h w
  apply ((r.scalar h w).product (r.absolute_speed h w)).congr
  filter_upwards [c,d] with N b k t u x
  have g : deriv (A N t) x ≠ 0 := norm_pos_iff.mp (p.trans_le (k t u x))
  change ((rate (raw (A N) t x)).im:ℂ)*(‖deriv (A N t) x‖:ℂ) =
    (normalDefect (A N) t x:ℂ)
  rw [← physical_rate (b t u) g,Complex.ofReal_mul,mul_comm]

theorem reference_normal (S : ℝ) (j : ℕ) :
    Small S j (physicalError (reference γ Z)) := by
  apply (reference_prepared h w S j).normal h w
  filter_upwards [eventually_gt_atTop (0:ℤ)] with N n t e
  exact Fourth.finite (reference_regular h w n e.1) 4

end

/-! ## All spatial Hölder exponents with a single constant -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


variable {A B D E : Sequence} {f : Site → ℂ}

def HolderError (S : ℝ) (A : Sequence) :=
  ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S,
    (∀ x, |normalDefect (A N) t x| ≤ C*(N:ℝ)⁻¹) ∧
    ∀ α ∈ Ioc (0:ℝ) 1, ∀ x y : ℝ,
      |normalDefect (A N) t y-normalDefect (A N) t x| ≤ (C*(N:ℝ)⁻¹)*|y-x|^α

theorem spatial_holder {f : ℝ → ℂ} (u : Terminal.Spatial 1 f M)
    (l : 0 ≤ M) {α : ℝ} (a : α ∈ Ioc (0:ℝ) 1) (x y : ℝ) :
    ‖f y-f x‖ ≤ (2*M)*|y-x|^α := by
  have h (x : ℝ) : ‖f x‖ ≤ M := by simpa using u.bound 0 (by decide) x
  by_cases e : y = x
  · subst y; rw [sub_self,norm_zero]; positivity
  have p := abs_pos.mpr (sub_ne_zero.mpr e)
  rcases le_total |y-x| 1 with g|g
  · have d (x : ℝ) (_ : x ∈ univ) : ‖deriv f x‖ ≤ M := by
      simpa using u.bound 1 le_rfl x
    have q := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => u.smooth.differentiable (by simp) z) d (mem_univ x) (mem_univ y)
    have t : |y-x| ≤ |y-x|^α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge p g a.2
    rw [Real.norm_eq_abs] at q
    exact q.trans (mul_le_mul (by linarith) t p.le (by positivity))
  exact (norm_sub_le _ _).trans (by
    nlinarith [h y,h x,Real.one_le_rpow g a.1.le])

theorem normal_holder (d : Small S 1 (physicalError A)) : HolderError S A := by
  obtain ⟨C,l,w⟩ := d.spatial
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [w,eventually_gt_atTop (0:ℤ)] with N s n t k
  constructor
  · intro x
    have u := (s t k).bound 0 (by decide) x
    simp only [iteratedDeriv_zero,physicalError,Complex.norm_real,Real.norm_eq_abs] at u
    exact u.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro α a x y
  have e := spatial_holder (s t k) (by positivity) a x y
  simpa only [physicalError,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,mul_assoc] using e

include h w
theorem reference_holder (S : ℝ) : HolderError S (reference γ Z) :=
  normal_holder (reference_normal h w S 1)

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.Prepared.absolute_speed
#print axioms MigrationGeometry.Carrier.Comparison.Prepared.normal
#print axioms MigrationGeometry.Carrier.Comparison.reference_normal
#print axioms MigrationGeometry.Carrier.Comparison.normal_holder
#print axioms MigrationGeometry.Carrier.Comparison.reference_holder
