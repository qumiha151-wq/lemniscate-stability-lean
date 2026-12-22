import Migration.Carrier.Comparison.RationalRate

/-! # The inverse-period vector error with perturbed reference inputs -/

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

def template (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) : Arrays :=
  fun N t x => localData γ Z (observe N t x)

def measure (X : Sequence) : Arrays := fun N => raw (X N)
def tangential (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (N : ℤ) (t x : ℝ) :=
  gauge γ Z (observe N t x)

def Prepared (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (S : ℝ) (j : ℕ) (P : Arrays) :=
  ∀ i, Tracks S j (entry P i) (entry (template γ Z) i)

def Small (S : ℝ) (j : ℕ) (A : Sequence) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop, ∀ {a b : ℝ}, Icc a b ⊆ Icc 0 S →
    Cap N j (fieldOf (t₀:=a) (t₁:=b) A N) (C*(N:ℝ)⁻¹)

theorem Tracks.change (r : Tracks S j A B) (u : Small S j (D-A)) : Tracks S j D B := by
  obtain ⟨M,p,v⟩ := r
  obtain ⟨K,l,s⟩ := u
  refine ⟨K+M,by positivity,?_⟩
  filter_upwards [v,s,eventually_gt_atTop (0:ℤ)] with N c h n a b k
  obtain ⟨e,m,z⟩ := c k
  have d : Cap N j (fieldOf (t₀:=a) (t₁:=b) D N - fieldOf A N) (K*(N:ℝ)⁻¹) := h k
  have t := d.add z
  have g := d.add e
  rw [sub_add_sub_cancel,← add_mul] at t
  rw [sub_add_cancel] at g
  exact ⟨g.enlarge (add_le_add_left (mul_le_of_le_one_right l (Orbit.unit_e n)) _),
    m.enlarge (le_add_of_nonneg_left l),t⟩

theorem Prepared.change (v : Prepared γ Z S j P)
    (u : ∀ i, Small S j (entry Q i - entry P i)) : Prepared γ Z S j Q :=
  fun i => (v i).change (u i)

include h w
theorem reference_prepared (S : ℝ) (j : ℕ) :
    Prepared γ Z S j (measure (reference γ Z)) :=
  fun i => (reference_jet h w i).tracks S j

theorem Prepared.reciprocal (v : Prepared γ Z S j P) :
    Tracks S j (entry P 0)⁻¹ (entry (template γ Z) 0)⁻¹ :=
  (v 0).inverse (reciprocal_smooth h w).along
    (fun {_} _ _ l _ => localSlope_ne h w (q:=observe _ _ _) l.1)

end

/-! ## The measured vector defect and the normalized normal error -/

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

def vectorError (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (P : Arrays) : Sequence :=
  fun N t x => residual (tangential γ Z N t x) (P N t x)
def scalarError (P : Arrays) : Sequence :=
  fun N t x => (rate (P N t x)).im

include h w
theorem tangential_bounded :
    Uniform (fun N t x => (tangential γ Z N t x : ℂ)) :=
  ((gauge_smooth h w).comp (k:=fun z => (z:ℂ))
    (fun _ _ => Complex.ofRealCLM.contDiff.contDiffAt)).along

theorem tangential_tracks (S : ℝ) (j : ℕ) :
    Tracks S j (fun N t x => (tangential γ Z N t x : ℂ))
      (fun N t x => (tangential γ Z N t x : ℂ)) := by
  have c := (gauge_smooth h w).comp (k:=fun z => (z:ℂ))
    (fun _ _ => Complex.ofRealCLM.contDiff.contDiffAt)
  exact (exact_profile (A:=along (fun y => (gauge γ Z y : ℂ))) c (fun {_} _ {_} _ _ => rfl)).tracks S j

include p₀

theorem Prepared.vector : Small S j (vectorError γ Z P) := by
  apply (residual_tracks p₀ (p₀.reciprocal h w) (tangential_tracks h w S j)).error_zero
  intro N _ t l x
  exact local_free h w (q:=observe N t x) l.1

theorem Prepared.scalar : Small S j (scalarError P) := by
  apply (rate_tracks p₀ (p₀.reciprocal h w)).imag.error_zero
  intro N _ t l x
  have k := local_free h w (q:=observe N t x) l.1
  have d := localSlope_ne h w (q:=observe N t x) l.1
  have u := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right d)
  change (((rate (localData γ Z (observe N t x))).im:ℝ):ℂ) = 0
  rw [u,Complex.ofReal_im,Complex.ofReal_zero]

end

/-! ## Nonvanishing, ellipticity error and the unshifted reference -/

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

theorem Small.spatial (u : Small S j A) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S,
      Terminal.Spatial j (A N t) (C*(N:ℝ)⁻¹) := by
  obtain ⟨C,l,v⟩ := u
  refine ⟨C,l,?_⟩
  filter_upwards [v] with N h t k
  exact Terminal.cap_spatial (h Subset.rfl) ⟨t,k⟩

theorem Tracks.difference (u : Tracks S j A B) : Small S j (A-B) := by
  obtain ⟨C,l,v⟩ := u
  refine ⟨C,l,?_⟩
  filter_upwards [v] with N h a b k
  exact (h k).2.2

include h w p₀
theorem Prepared.immersed :
    ∃ m, 0 < m ∧ ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S, ∀ x, m ≤ ‖(P N t x).1‖ := by
  obtain ⟨m,p,v⟩ := frozen_speed h w S
  obtain ⟨C,_,d⟩ := (p₀ 0).difference
  refine ⟨m/2,half_pos p,?_⟩
  filter_upwards [d,Orbit.eventually_small C p] with N c h t l x
  have e : ‖localSlope γ Z (observe N t x)‖ - ‖(P N t x).1‖ ≤ C*(N:ℝ)⁻¹ := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [norm_sub_rev]
    exact (c Subset.rfl).point (⟨t,l⟩,x)
  linarith [v (observe N t x) l]

theorem Prepared.leading :
    Small S j (fun N t x => (speedScale (P N t x).1:ℂ) -
      (speedScale (localSlope γ Z (observe N t x)):ℂ)) :=
  (p₀.reciprocal h w).speed.difference

omit p₀
theorem reference_defect (S : ℝ) (j : ℕ) :
    Small S j (vectorError γ Z (measure (reference γ Z))) ∧
    Small S j (scalarError (measure (reference γ Z))) :=
  ⟨(reference_prepared h w S j).vector h w,(reference_prepared h w S j).scalar h w⟩

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.reference_prepared
#print axioms MigrationGeometry.Carrier.Comparison.Prepared.reciprocal
#print axioms MigrationGeometry.Carrier.Comparison.Prepared.vector
#print axioms MigrationGeometry.Carrier.Comparison.Prepared.scalar
#print axioms MigrationGeometry.Carrier.Comparison.Small.spatial
#print axioms MigrationGeometry.Carrier.Comparison.Prepared.immersed
#print axioms MigrationGeometry.Carrier.Comparison.Prepared.leading
#print axioms MigrationGeometry.Carrier.Comparison.reference_defect
