import Migration.Carrier.Comparison.CellGauge

/-! # Positive speed and uniform Fourier estimates for the moving reference gauge -/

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
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {l : E} {u : E → Fields} {f k : E → ℂ}

theorem cubic_smooth {d : E → ℂ}
    (m : ContDiffAt ℝ ∞ f l) (n : ContDiffAt ℝ ∞ k l) (v : ContDiffAt ℝ ∞ d l) :
    ContDiffAt ℝ ∞ (fun i => Modulation.cubic (f i) (k i) (d i)) l :=
  (((((imagC v).sub ((contDiffAt_const.mul (realC m)).mul (imagC n))).sub
    ((realC n).mul (imagC m))).add
      ((contDiffAt_const.mul ((realC m).pow 2)).mul (imagC m)))).add
        (((imagC m).pow 3).div_const _)

theorem lower_smooth (m : ContDiffAt ℝ ∞ f l) (n : ContDiffAt ℝ ∞ k l) :
    ContDiffAt ℝ ∞ (fun i => lowerTerm (f i) (k i)) l :=
  cubic_smooth m (n.sub (m.pow 2))
    ((((contDiffAt_const.mul m).mul n).neg).add (contDiffAt_const.mul (m.pow 3)))

theorem rate_smooth (r : p.1 ≠ 0) : ContDiffAt ℝ ∞ rate p := by
  have u : ContDiffAt ℝ ∞ (fun z : Fields => z) p := contDiffAt_id
  have k := lower_smooth (divC u.snd.fst u.fst r) (divC u.snd.snd.fst u.fst r)
  have a : ContDiffAt ℝ ∞ principal p :=
    (divC u.snd.snd.snd.fst u.fst r).add (contDiffAt_const.mul (castC k))
  exact (divC u.snd.snd.snd.snd u.fst r).add
    ((castC ((speedScale_smooth r).comp p u.fst)).mul a)

theorem residual_smooth {m : E → ℝ} (d : ContDiffAt ℝ ∞ m l) (h : ContDiffAt ℝ ∞ u l)
    (n : (u l).1 ≠ 0) : ContDiffAt ℝ ∞ (fun i => residual (m i) (u i)) l :=
  (((rate_smooth n).comp l h).sub (castC d)).mul h.fst

variable (h : Phase γ) (w : Forward Z)
include h w

theorem gauge_smooth : Smooth (gauge γ Z) := by
  have a := (data_smooth h w).comp (k:=rate)
    (fun p b => rate_smooth (p:=localData γ Z p) (localSlope_ne h w b))
  exact a.comp (k:=fun z => z.re) (fun _ _ => Complex.reCLM.contDiff.contDiffAt)

theorem reciprocal_smooth :
    Smooth (fun p => (localSlope γ Z p)⁻¹) :=
  (slope_smooth h w).comp (k:=fun z => z⁻¹)
    (fun p b => (contDiffAt_id (x:=localSlope γ Z p)).inv (localSlope_ne h w b))

theorem leading_smooth : Smooth (fun p => speedScale (localSlope γ Z p)) :=
  (slope_smooth h w).comp (k:=speedScale)
    (fun _ b => speedScale_smooth (localSlope_ne h w b))

end

/-! ## Uniform bounds on arbitrary subintervals, including a positive lower speed -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

def observe (N : ℤ) (t x : ℝ) : Site := (t,(N:ℝ)⁻¹*x,x)

def readAt (f : Site → ℂ) (N : ℤ) : Field t₀ t₁ :=
  fun z => f (observe N z.1 z.2)

def Controlled (S : ℝ) (j : ℕ) (f : Site → ℂ) (M : ℝ) : Prop :=
  ∀ {t₀ t₁ : ℝ}, Icc t₀ t₁ ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
    Cap N j (readAt (t₀:=t₀) (t₁:=t₁) f N) M

variable {f : Site → ℂ} (a₀ : Smooth f)
include a₀

theorem Smooth.uniform (S : ℝ) (j : ℕ) : ∃ M, 0 ≤ M ∧ Controlled S j f M := by
  obtain ⟨C,c,d⟩ := (a₀.family S).uniform isCompact_Icc j
  refine ⟨C,c,?_⟩
  intro t₀ t₁ u N n
  let path : C(Icc t₀ t₁,Icc 0 S) :=
    ⟨fun t => ⟨t,u t.property⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨p,s⟩ := d path n (fun t x => f (observe N t x)) (fun _ _ => rfl)
  exact Wiener.Bound.expansion s

theorem Smooth.bounded (S : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ p : Site, p.1 ∈ Icc 0 S → ‖f p‖ ≤ M := by
  obtain ⟨C,c,v⟩ := (a₀.family S).bounded isCompact_Icc
  exact ⟨C,c,fun p u => v _ u p.2.1 p.2.2⟩

omit a₀
include h w

theorem frozen_speed (S : ℝ) : ∃ m, 0 < m ∧
    ∀ p : Site, p.1 ∈ Icc 0 S → m ≤ ‖localSlope γ Z p‖ := by
  obtain ⟨C,c,v⟩ := (reciprocal_smooth h w).bounded S
  refine ⟨(C+1)⁻¹,by positivity,?_⟩
  intro p u
  have a := v p u
  rw [norm_inv] at a
  have y := one_div_le_one_div_of_le (inv_pos.mpr (norm_pos_iff.mpr
    (localSlope_ne h w (q:=p) u.1))) (a.trans (le_add_of_nonneg_right zero_le_one))
  simpa only [one_div,inv_inv] using y

theorem leading_positive (S : ℝ) : ∃ m, 0 < m ∧
    ∀ p : Site, p.1 ∈ Icc 0 S → m ≤ speedScale (localSlope γ Z p) := by
  obtain ⟨C,c,v⟩ := (slope_smooth h w).bounded S
  refine ⟨((C+1)^4)⁻¹,by positivity,?_⟩
  intro p u
  rw [speedScale_eq]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le
    (pow_pos (norm_pos_iff.mpr (localSlope_ne h w u.1)) _)
    (pow_le_pow_left₀ (norm_nonneg _) ((v p u).trans (le_add_of_nonneg_right zero_le_one)) _)

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.rate_smooth
#print axioms MigrationGeometry.Carrier.Comparison.gauge_smooth
#print axioms MigrationGeometry.Carrier.Comparison.leading_smooth
#print axioms MigrationGeometry.Carrier.Comparison.Smooth.uniform
#print axioms MigrationGeometry.Carrier.Comparison.frozen_speed
#print axioms MigrationGeometry.Carrier.Comparison.leading_positive
