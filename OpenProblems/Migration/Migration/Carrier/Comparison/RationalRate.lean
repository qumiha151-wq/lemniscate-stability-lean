import Migration.Carrier.Comparison.TrackingAlgebra

/-! # Propagation through the principal part and the nonlinear curvature terms -/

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

variable (r : Tracks S j A B)

def project (g : ℂ → ℂ) (A : Sequence) : Sequence :=
  fun N t x => g (A N t x)

include r
theorem Tracks.real :
    Tracks S j (project (fun z => z.re) A) (project (fun z => z.re) B) := by
  have e (u : Sequence) :
      project (fun z => z.re) u = (u+Star.star u)*(fun _ _ _ => (2:ℂ)⁻¹) := by
    funext N t x
    simp only [project,Complex.re_eq_add_conj,div_eq_mul_inv]
    rfl
  rw [e,e]
  exact (r.add r.star).mul (Tracks.constant S j _)

theorem Tracks.imag :
    Tracks S j (project (fun z => z.im) A) (project (fun z => z.im) B) := by
  have e (u : Sequence) :
      project (fun z => z.im) u = (u-Star.star u)*(fun _ _ _ => (2*Complex.I)⁻¹) := by
    funext N t x
    simp only [project,Complex.im_eq_sub_conj,div_eq_mul_inv]
    rfl
  rw [e,e]
  exact (r.sub r.star).mul (Tracks.constant S j _)

omit r
theorem speed_formula (z : ℂ) :
    (speedScale z:ℂ) = (z⁻¹*conj z⁻¹)^2 := by
  rw [speedScale,Complex.ofReal_inv,Complex.ofReal_pow,← Complex.mul_conj,map_inv₀,
    ← mul_inv,inv_pow]

theorem Tracks.speed (d : Tracks S j A⁻¹ B⁻¹) :
    Tracks S j (project (fun z => speedScale z) A) (project (fun z => speedScale z) B) := by
  unfold project
  simp only [speed_formula]
  exact (d.mul d.star).pow 2

theorem Tracks.divide (u : Tracks S j A B) (v : Tracks S j D⁻¹ E⁻¹) :
    Tracks S j (A/D) (B/E) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact u.mul v

end

/-! ## Applying the tracking algebra to the geometric cubic -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


variable {A B D E : Sequence} {f : Site → ℂ}

variable {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : Sequence}

theorem Tracks.cubic (q₀ : Tracks S j A B) (q₁ : Tracks S j A₁ B₁)
    (q₂ : Tracks S j A₂ B₂) :
    Tracks S j (fun N t x => (Modulation.cubic (A N t x) (A₁ N t x) (A₂ N t x):ℂ))
      (fun N t x => (Modulation.cubic (B N t x) (B₁ N t x) (B₂ N t x):ℂ)) := by
  simp only [Modulation.cubic,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv]
  have a := q₂.imag.sub (((Tracks.constant S j 3).mul q₀.real).mul q₁.imag)
  have b := a.sub (q₁.real.mul q₀.imag)
  have c := b.add (((Tracks.constant S j 2).mul (q₀.real.pow 2)).mul q₀.imag)
  exact c.add ((q₀.imag.pow 3).mul (Tracks.constant S j (2:ℂ)⁻¹))

theorem Tracks.lower (q₀ : Tracks S j A B) (q₁ : Tracks S j A₁ B₁) :
    Tracks S j (fun N t x => (lowerTerm (A N t x) (A₁ N t x):ℂ))
      (fun N t x => (lowerTerm (B N t x) (B₁ N t x):ℂ)) := by
  have a := q₁.sub (q₀.pow 2)
  have b := ((Tracks.constant S j (-3)).mul q₀).mul q₁
  have c := b.add ((Tracks.constant S j 2).mul (q₀.pow 3))
  simp only [lowerTerm,← neg_mul]
  exact q₀.cubic a c

end

/-! ## From the five input functions to the full vector defect -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


variable {A B D E : Sequence} {f : Site → ℂ}

variable {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : Sequence}

abbrev Arrays := ℤ → ℝ → ℝ → Fields
def entry (P : Arrays) (i : Fin 5) : Sequence := fun N t x => Orbit.component i (P N t x)
def readRate (P : Arrays) : Sequence := fun N t x => rate (P N t x)

variable {P Q : Arrays}

theorem rate_tracks (d : ∀ i, Tracks S j (entry P i) (entry Q i))
    (l : Tracks S j (entry P 0)⁻¹ (entry Q 0)⁻¹) :
    Tracks S j (readRate P) (readRate Q) := by
  have c := ((d 1).divide l).lower ((d 2).divide l)
  have a := ((d 3).divide l).add ((Tracks.constant S j Complex.I).mul c)
  exact ((d 4).divide l).add (l.speed.mul a)

theorem residual_tracks {G : ℤ → ℝ → ℝ → ℝ}
    (d : ∀ i, Tracks S j (entry P i) (entry Q i))
    (l : Tracks S j (entry P 0)⁻¹ (entry Q 0)⁻¹)
    (m : Tracks S j (fun N t x => (G N t x:ℂ)) (fun N t x => (G N t x:ℂ))) :
    Tracks S j (fun N t x => residual (G N t x) (P N t x))
      (fun N t x => residual (G N t x) (Q N t x)) :=
  ((rate_tracks d l).sub m).mul (d 0)

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.speed_formula
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.speed
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.lower
#print axioms MigrationGeometry.Carrier.Comparison.rate_tracks
#print axioms MigrationGeometry.Carrier.Comparison.residual_tracks
