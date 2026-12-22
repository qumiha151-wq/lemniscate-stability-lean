import Migration.Carrier.Smoothing.ModeDissipation

/-! # Arbitrary spatial regularity for positive times through the terminal slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Smoothing

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Frequency LongPeriod CellFourier
variable {k : ℕ} {n : ℤ} {M K : ℝ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℝ}

def ModeLaw (a b : ℝ) (α : ℝ → ℝ) (X V : ℝ → ℝ → ℂ) :=
  ∀ (n : ℤ) t, t ∈ Icc a b → HasDerivWithinAt (fun s => cf 0 (X s) n)
    (cf 0 (V t) n - (α t * |(n:ℝ)|^4) • cf 0 (X t) n) (Icc a b) t

theorem in_modes (d : EqualFlow a b κ X) :
    ModeLaw a b (fun t => diffusion (X t)) X (fun t => remainder κ (X t)) := by
  intro n t h
  apply (cf_time (X:=X) d.spatial.continuous d.velocity d.time h n).congr_deriv
  have u : ContDiff ℝ 4 (X t) := (d.toImmersion.space h).of_le (by decide)
  have v : Continuous (iteratedDeriv 4 (X t)) := u.continuous_iteratedDeriv 4 (by decide)
  rw [show balancedVelocity κ (X t) = fun x =>
    remainder κ (X t) x - diffusion (X t) • iteratedDeriv 4 (X t) x from
      funext (fourth_identity d h),
    cf_difference (at_slice (remainder_cont d.toImmersion κ) h) v,
    cf_four (d.closed t h) u,smul_smul]

theorem uniform_diffusion (d : Immersion a b X) :
    ∃ D, 0 < D ∧ ∀ t ∈ Icc a b, D ≤ diffusion (X t) :=
  isCompact_Icc.exists_forall_le' (f:=fun t => diffusion (X t))
    (continuousOn_iff_continuous_domRestrict.mpr (diffusion_cont d))
    (fun _ h => diffusion_pos d h)

theorem fourth_gain {α : ℝ → ℝ} {D : ℝ}
    (p : a < c) (q : c ≤ b) (m : 0 < D) (z : ∀ t ∈ Icc a b, D ≤ α t)
    (l : ModeLaw a b α X V) (e : ∀ t ∈ Icc a b, Frequency.Cyclic (X t))
    (u : Absolute a b j X) (v : Absolute a b j V) : Absolute c b (j+4) X := by
  have s : Icc c b ⊆ Icc a b := Icc_subset_Icc p.le le_rfl
  obtain ⟨A,g,w⟩ := u.bounds
  obtain ⟨B,h,r⟩ := v.bounds
  have f : Summable (fun n => ((b-a)*B n + A n)/(D*(c-a))) := by
    simp only [div_eq_mul_inv]
    exact ((h.mul_left (b-a)).add g).mul_right _
  apply multiplier_gain (u.restrict s).spatial.cont (fun _ k => e _ (s k)) f
  · intro n
    exact div_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr (p.le.trans q)) (r n).1) (w n).1)
      (mul_pos m (sub_pos.mpr p)).le
  intro n _ t y
  exact cutoff_bound (u:=fun s => cf 0 (X s) n) (v:=fun s => cf 0 (V s) n)
    p m (pow_nonneg (abs_nonneg _) 4) (pow_nonneg (wt_pos n).le j)
    z (l n) (w n).2 (r n).2 y

end

/-! ## All spatial orders at positive time, including the terminal slice -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Frequency LongPeriod CellFourier
variable {k : ℕ} {n : ℤ} {M K : ℝ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℝ}

variable {a' b' : ℝ}

theorem smaller {E : Type} [TopologicalSpace E] {F : ℝ → ℝ → E}
    (k : Icc a' b' ⊆ Icc a b) (h : Continuous (family a b F)) :
    Continuous (family a' b' F) :=
  h.comp (f:=fun y : Cylinder a' b' => ((⟨(y.1:ℝ),k y.1.property⟩ : Icc a b),y.2))
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)

theorem subslab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (k : Icc a' b' ⊆ Icc a b) (h : Slab a b j F) : Slab a' b' j F :=
  ⟨fun _ u => h.slices _ (k u),fun _ r => smaller k (h.joint _ r)⟩

theorem equal_restrict (d : EqualFlow a b κ X) (k : Icc a' b' ⊆ Icc a b) :
    EqualFlow a' b' κ X :=
  ⟨⟨slab_equiv.mp (subslab k (slab_equiv.mpr d.spatial)),
    fun _ u => d.closed _ (k u),fun _ u => d.speed _ (k u)⟩,
    fun _ u => d.scale _ (k u),fun _ u x => (d.time _ (k u) x).mono k,
    fun _ u => (d.length _ (k u)).mono k⟩

theorem step (d : EqualFlow a b κ X) (p : a < c) (q : c ≤ b)
    (u : Absolute a b (j+3) X) : Absolute c b (j+4) X := by
  obtain ⟨D,m,h⟩ := uniform_diffusion d.toImmersion
  exact fourth_gain p q m h (in_modes d) d.closed (u.lower (Nat.le_add_right _ _))
    (remainder_order d u)

/-- No derivative or time uniformity is required beyond the original five
at the left face. The right face is included at every order. -/
theorem all_moments (d : EqualFlow a b κ X) (p : a < c) (q : c ≤ b) (j : ℕ) :
    Absolute c b (j+3) X := by
  induction j generalizing c with
  | zero => exact (initial_order d.toImmersion).restrict (Icc_subset_Icc p.le le_rfl)
  | succ j ih =>
    obtain ⟨z,r,u⟩ := exists_between p
    exact step (equal_restrict d (Icc_subset_Icc r.le le_rfl)) u q
      (ih r (u.le.trans q))

theorem spatial_gain (d : EqualFlow a b κ X) (p : a < c) (q : c ≤ b) (j : ℕ) :
    Slab c b j X :=
  (all_moments d p q j).spatial.lower (Nat.le_add_right _ _)

theorem smooth_terminal (d : EqualFlow a b κ X) (p : a < t) (q : t ≤ b) :
    ContDiff ℝ ∞ (X t) := by
  rw [contDiff_infty]
  exact fun j => (spatial_gain d p q j).slices _ (left_mem_Icc.mpr q)

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.in_modes
#print axioms MigrationGeometry.Carrier.Smoothing.fourth_gain
#print axioms MigrationGeometry.Carrier.Smoothing.step
#print axioms MigrationGeometry.Carrier.Smoothing.all_moments
#print axioms MigrationGeometry.Carrier.Smoothing.spatial_gain
#print axioms MigrationGeometry.Carrier.Smoothing.smooth_terminal
