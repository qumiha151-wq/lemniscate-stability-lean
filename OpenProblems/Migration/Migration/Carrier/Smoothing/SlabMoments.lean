import Migration.Carrier.Smoothing.ScalarDiffusion

/-! # Absolute Fourier moments on a compact time interval -/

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

/-- Finiteness in the uniform-in-time weighted Wiener algebra. -/
def Absolute (a b : ℝ) (j : ℕ) (X : ℝ → ℝ → ℂ) :=
  ∃ M, Cap 1 j (family a b X) M

def PathsBound (a b : ℝ) (j : ℕ) (X : ℝ → ℝ → ℂ) (A : ℤ → ℝ) :=
  ∀ n, 0 ≤ A n ∧ ∀ t ∈ Icc a b, wt n ^ j * ‖cf 0 (X t) n‖ ≤ A n

theorem standard_weight : LongPeriod.weight 1 = wt := by
  funext n
  simp [LongPeriod.weight,waveNo,wt]

def spectra (c : Continuous (family a b X)) (n : ℤ) : Paths a b :=
  ⟨fun t => cf 0 (X t) n,cf_continuous c n⟩

theorem Absolute.bounds (w : Absolute a b j X) :
    ∃ A, Summable A ∧ PathsBound a b j X A := by
  obtain ⟨_,p,s,e,_⟩ := w
  refine ⟨fun n => wt n ^ j * ‖p n‖,by rwa [standard_weight] at s,fun n =>
    ⟨mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _),fun t h => ?_⟩⟩
  have v : cf 0 (X t) n = p n ⟨t,h⟩ := by
    simpa only [e,Int.cast_one,one_mul,family] using Wiener.recover (by decide : (0:ℤ)<1) s ⟨t,h⟩ n
  rw [v]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (pow_nonneg (wt_pos _).le _)

theorem of_bounds {A : ℤ → ℝ} (c : Continuous (family a b X))
    (e : ∀ t ∈ Icc a b, Frequency.Cyclic (X t)) (s : Summable A)
    (w : PathsBound a b j X A) : Absolute a b j X := by
  let p := spectra c
  have r : OrderSum (LongPeriod.weight 1) j p := by
    rw [standard_weight]
    apply s.of_nonneg_of_le
    · exact fun n => mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _)
    intro n
    rw [mul_comm,← le_div_iff₀ (pow_pos (wt_pos _) _)]
    apply (ContinuousMap.norm_le _ (div_nonneg (w n).1 (pow_pos (wt_pos _) _).le)).mpr
    intro t
    rw [le_div_iff₀ (pow_pos (wt_pos _) _),mul_comm]
    exact (w n).2 _ t.property
  refine ⟨_,p,r,?_,le_rfl⟩
  funext y
  have u : Summable (fun n => ‖cf 0 (X y.1) n‖) :=
    (Reconstruction.absolute r).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => ContinuousMap.norm_coe_le_norm (p n) y.1)
  have v := CellFourier.recover (e _ y.1.property) (at_slice c y.1.property) u y.2
  apply (value_sum y.1 y.2 r).unique
  apply v.congr_fun
  intro n
  rw [tone_scaled,Int.cast_one,inv_one,one_mul]
  rfl

theorem Absolute.spatial (w : Absolute a b j X) : Slab a b j X := by
  obtain ⟨_,v⟩ := w
  exact slab_equiv.mpr (SpatialTrace.of_cap (by decide : (0:ℤ)<1) v)

theorem Absolute.lower (w : Absolute a b j X) (h : i ≤ j) : Absolute a b i X := by
  obtain ⟨_,v⟩ := w
  exact ⟨_,Comparison.lower_cap v h⟩

theorem Absolute.diff (w : Absolute a b (j+1) X) :
    Absolute a b j (fun t => deriv (X t)) := by
  obtain ⟨_,v⟩ := w
  have h := Damped.bounded_derivatives (k:=1) (i:=1) v le_rfl
  have e : Damped.jet 1 (family a b X) = family a b (fun t => deriv (X t)) := by
    funext y
    rw [Damped.jet,iteratedDeriv_one]
    rfl
  rw [e] at h
  exact ⟨_,h⟩

end

/-! ## Two extra derivatives give an absolute majorant uniform in time -/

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

theorem coeff_decay (v : Slab a b j X)
    (e : ∀ t ∈ Icc a b, Frequency.Cyclic (X t)) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ n, wt n ^ j * ‖cf 0 (X t) n‖ ≤ C := by
  induction j generalizing X with
  | zero =>
    obtain ⟨C,h⟩ := (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn
      v.cont.continuousOn
    refine ⟨max 0 C,le_max_left _ _,fun t k n => ?_⟩
    rw [pow_zero,one_mul]
    exact (cf_bound (f:=X t) (fun x u => h (⟨t,k⟩,x) ⟨mem_univ _,u⟩) 0 n).trans
      (le_max_right _ _)
  | succ j ih =>
    obtain ⟨A,p,g⟩ := ih (v.lower (Nat.le_succ _)) e
    obtain ⟨B,q,r⟩ := ih v.partial (fun t h => cyclic_d (e t h))
    refine ⟨A+B,add_nonneg p q,fun t h n => ?_⟩
    rw [pow_succ,mul_assoc,weight_step (e t h) (v.d h)
      (at_slice v.partial.cont h),mul_add]
    exact add_le_add (g t h n) (r t h n)

theorem absolute_of_spatial (v : Slab a b (j+2) X)
    (e : ∀ t ∈ Icc a b, Frequency.Cyclic (X t)) : Absolute a b j X := by
  obtain ⟨C,w,d⟩ := coeff_decay v e
  apply of_bounds v.cont e (kernel_sum.mul_left C)
  intro n
  refine ⟨mul_nonneg w (by unfold kernel; positivity),fun t k => ?_⟩
  change wt n ^ j * ‖cf 0 (X t) n‖ ≤ C * Frequency.kernel n
  rw [Frequency.kernel,← div_eq_mul_one_div,le_div_iff₀ (sq_pos_of_pos (wt_pos _)),mul_right_comm,
    ← pow_add]
  exact d _ k n

theorem initial_order (d : Immersion a b X) : Absolute a b 3 X :=
  absolute_of_spatial (slab_equiv.mpr d.spatial) d.closed

theorem fixed_order {u : ℝ → ℂ} (w : Continuous fun t : Icc a b => u t) :
    Absolute a b j (fun t _ => u t) :=
  absolute_of_spatial (slab_fixed w) (fun _ _ _ => rfl)

theorem Absolute.restrict {a' b' : ℝ} (w : Absolute a b j X)
    (h : Icc a' b' ⊆ Icc a b) : Absolute a' b' j X := by
  obtain ⟨A,s,v⟩ := w.bounds
  have c : Continuous (family a' b' X) :=
    w.spatial.cont.comp (f:=fun y : Cylinder a' b' => ((⟨(y.1:ℝ),h y.1.property⟩ : Icc a b),y.2))
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  have u : ∀ t ∈ Icc a' b', Frequency.Cyclic (X t) := by
    obtain ⟨_,r⟩ := w
    intro t k
    have v := (Damped.field_regular (by decide : (0:ℤ) < 1) r).2 ⟨t,h k⟩
    rw [Int.cast_one,one_mul] at v
    exact v
  exact of_bounds c u s fun n => ⟨(v n).1,fun _ k => (v n).2 _ (h k)⟩

end

/-! ## Gaining derivatives with a multiplier away from the constant mode -/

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

theorem abs_mode (v : n ≠ 0) : 1 ≤ |(n:ℝ)| := by
  exact_mod_cast Int.one_le_abs v

theorem weight_compare (v : n ≠ 0) (k : ℕ) : wt n ^ k ≤ 2^k * |(n:ℝ)| ^ k := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (wt_pos _).le
  rw [wt]
  linarith [abs_mode v]

/-- For a derivative multiplier it suffices to estimate nonconstant modes. -/
theorem multiplier_gain {A : ℤ → ℝ} (c : Continuous (family a b X))
    (e : ∀ t ∈ Icc a b, Frequency.Cyclic (X t)) (s : Summable A)
    (w : ∀ n, 0 ≤ A n)
    (v : ∀ n : ℤ, n ≠ 0 → ∀ t ∈ Icc a b,
      wt n ^ j * (|(n:ℝ)| ^ k * ‖cf 0 (X t) n‖) ≤ A n) :
    Absolute a b (j+k) X := by
  let R := ‖spectra c 0‖
  have u : 0 ≤ R := norm_nonneg _
  apply of_bounds c e ((s.mul_left (2^k)).add (kernel_sum.mul_left R))
  intro n
  have z := mul_nonneg (show 0 ≤ (2:ℝ)^k by positivity) (w n)
  have y := mul_nonneg u (show 0 ≤ Frequency.kernel n by unfold Frequency.kernel; positivity)
  refine ⟨add_nonneg z y,fun t h => ?_⟩
  by_cases r : n = 0
  · apply le_add_of_nonneg_of_le z
    subst n
    simp only [Frequency.kernel,wt,Int.cast_zero,abs_zero,add_zero,one_pow,div_one,mul_one,one_mul]
    exact ContinuousMap.norm_coe_le_norm (spectra c 0) ⟨t,h⟩
  apply le_add_of_le_of_nonneg _ y
  rw [pow_add,mul_assoc]
  calc
    _ ≤ wt n ^ j * ((2^k * |(n:ℝ)| ^ k) * ‖cf 0 (X t) n‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (weight_compare r k) (norm_nonneg _))
        (pow_nonneg (wt_pos _).le _)
    _ = 2^k * (wt n ^ j * (|(n:ℝ)| ^ k * ‖cf 0 (X t) n‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (v n r t h) (by positivity)

theorem primitive_gain (c : Continuous (family a b X))
    (e : ∀ t ∈ Icc a b, Frequency.Cyclic (X t))
    (v : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (X t) (V t x) x) (z : Absolute a b j V) :
    Absolute a b (j+1) X := by
  obtain ⟨A,s,d⟩ := z.bounds
  apply multiplier_gain c e s (fun n => (d n).1)
  intro n _ t h
  have u := (d n).2 _ h
  rw [cf_deriv (cyclic_zero.mpr (e t h)) (v t h) (at_slice z.spatial.cont h),
    norm_mul,norm_mul,symbol_norm,Complex.norm_I,mul_one,freq,add_zero] at u
  rw [pow_one]
  exact u

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.of_bounds
#print axioms MigrationGeometry.Carrier.Smoothing.Absolute.bounds
#print axioms MigrationGeometry.Carrier.Smoothing.Absolute.diff
#print axioms MigrationGeometry.Carrier.Smoothing.absolute_of_spatial
#print axioms MigrationGeometry.Carrier.Smoothing.initial_order
#print axioms MigrationGeometry.Carrier.Smoothing.Absolute.restrict
#print axioms MigrationGeometry.Carrier.Smoothing.multiplier_gain
#print axioms MigrationGeometry.Carrier.Smoothing.primitive_gain
