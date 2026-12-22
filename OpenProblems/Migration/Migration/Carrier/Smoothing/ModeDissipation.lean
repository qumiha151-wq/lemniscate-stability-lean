import Migration.Carrier.Smoothing.ThirdOrderBound

/-! # Time differentiation of spatial modes and a cutoff estimate up to the terminal face -/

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

/-- Extend the continuous velocity first, and integrate it. This gives the mode
derivative even on the two time faces without assuming a smooth extension. -/
theorem cf_time (c : Continuous (family a b X)) (v : Continuous (family a b V))
    (k : ∀ u ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => X s x) (V u x) (Icc a b) u)
    (h : t ∈ Icc a b) (n : ℤ) :
    HasDerivWithinAt (fun s => cf 0 (X s) n) (cf 0 (V t) n) (Icc a b) t := by
  have l := h.1.trans h.2
  let G (p : ℝ × ℝ) := V (projIcc a b l p.1) p.2
  let F (p : ℝ × ℝ) := (∫ u in a..p.1, G (u,p.2)) + X a p.2
  have g : Continuous G := v.comp (f:=fun p : ℝ × ℝ => (projIcc a b l p.1,p.2)) ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have f : Continuous F := by
    have m : Continuous (fun q : (ℝ × ℝ) × ℝ => G (q.2,q.1.2)) :=
      g.comp (continuous_snd.prodMk continuous_fst.snd)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : ℝ × ℝ => fun u => G (u,p.2)) m continuous_fst).add
        ((at_slice c (left_mem_Icc.mpr l)).comp continuous_snd)
  have gc (x : ℝ) : Continuous (fun s => G (s,x)) :=
    g.comp (continuous_id.prodMk continuous_const)
  have idG (s) (u : s ∈ Icc a b) : Evolution.slice G s = V s := by
    funext y
    change V (projIcc a b l s) y = _
    rw [projIcc_of_mem l u]
  have idF (s) (u : s ∈ Icc a b) : Evolution.slice F s = X s := by
    funext x
    have w (y) (i : y ∈ Ioo a s) : HasDerivAt (fun z => X z x) (G (y,x)) y := by
      have m := Ioo_subset_Ioo le_rfl u.2 i
      rw [show G (y,x) = V y x from congrFun (idG y (Ioo_subset_Icc_self m)) x]
      exact (k y (Ioo_subset_Icc_self m) x).hasDerivAt (Icc_mem_nhds m.1 m.2)
    change (∫ u in a..s, G (u,x)) + X a x = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.1
      ((family_time c x).mono (Icc_subset_Icc le_rfl u.2)) w
      ((gc x).intervalIntegrable _ _),sub_add_cancel]
  have r := cf_parameter f g (fun s x =>
    ((gc x).integral_hasStrictDerivAt a s).hasDerivAt.add_const (X a x)) n t
  rw [idG _ h] at r
  exact r.hasDerivWithinAt.congr (fun s u => by rw [idF s u]) (by rw [idF _ h])

theorem cf_spatial (p : Frequency.Cyclic γ) (u : ContDiff ℝ j γ) (n : ℤ) :
    cf 0 (iteratedDeriv j γ) n = (symbol 0 n * Complex.I)^j * cf 0 γ n := by
  induction j generalizing γ with
  | zero => rw [iteratedDeriv_zero,pow_zero,one_mul]
  | succ j ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv] at u
    rw [iteratedDeriv_succ',ih (cyclic_d p) u.2.2,cf_deriv (cyclic_zero.mpr p)
      (fun x => (u.1 x).hasDerivAt) u.2.2.continuous,pow_succ]
    simp only [mul_assoc]

theorem cf_four (p : Frequency.Cyclic γ) (u : ContDiff ℝ 4 γ) (n : ℤ) :
    cf 0 (iteratedDeriv 4 γ) n = |(n:ℝ)|^4 • cf 0 γ n := by
  rw [cf_spatial (j:=4) p u,mul_pow,Complex.I_pow_four,mul_one,symbol,add_zero,
    Complex.real_smul,Even.pow_abs (by decide : Even (4:ℕ)),Complex.ofReal_pow]

theorem cf_difference (c : Continuous γ) (e : Continuous η) (r : ℝ) (n : ℤ) :
    cf 0 (fun x => γ x - r • η x) n = cf 0 γ n - r • cf 0 η n := by
  simp only [sub_eq_add_neg,Complex.real_smul,← neg_mul]
  rw [cf_add (g:=fun x => -(r:ℂ) * η x) _ _ c ((continuous_const (y:=-(r:ℂ))).mul e),cf_const_mul]

end

/-! ## The maximum estimate for a time dependent damping coefficient -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}

variable {u v : ℝ → ℂ} {α φ : ℝ → ℝ} {D C : ℝ}

theorem rising_left (e : a < t) (h : t ≤ b)
    (p : IsMaxOn φ (Icc a b) t) (k : HasDerivWithinAt φ D (Icc a b) t) :
    0 ≤ D := by
  have w : 𝓝[<] t ≤ 𝓝[Icc a b \ {t}] t := by
    rw [nhdsWithin]
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT e] with r q
    exact ⟨⟨q.1.le,q.2.le.trans h⟩,q.2.ne⟩
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp k).mono_left w)
  filter_upwards [Ioo_mem_nhdsLT e] with r q
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (p ⟨q.1.le,q.2.le.trans h⟩))
    (sub_nonpos.mpr q.2.le)

theorem radial_bound {z w : ℂ} {D : ℝ} (h : 0 ≤ 2 * inner ℝ z (w - D • z)) :
    D * ‖z‖ ≤ ‖w‖ := by
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  rcases (norm_nonneg z).eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ e
  calc
    _ = D * ‖z‖ ^ 2 := by ring
    _ ≤ inner ℝ z w := by linarith
    _ ≤ ‖z‖ * ‖w‖ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) z w)

theorem damping_bound (z : u a = 0) (d : 0 ≤ D)
    (h : ∀ s ∈ Icc a b, D ≤ α s)
    (k : ∀ s ∈ Icc a b, HasDerivWithinAt u (v s - α s • u s) (Icc a b) s)
    (m : ∀ s ∈ Icc a b, ‖v s‖ ≤ C) (e : t ∈ Icc a b) :
    D * ‖u t‖ ≤ C := by
  have c : ContinuousOn u (Icc a b) := fun s w => (k s w).continuousWithinAt
  obtain ⟨r,w,p⟩ := isCompact_Icc.exists_isMaxOn ⟨t,e⟩ (c.norm.pow 2)
  have q : ‖u t‖ ≤ ‖u r‖ := le_of_sq_le_sq (p e) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left q d).trans ?_
  rcases w.1.eq_or_lt with y|y
  · rw [← y,z,norm_zero,mul_zero]
    exact (norm_nonneg _).trans (m r w)
  have b₀ := rising_left y w.2 p (k r w).norm_sq
  exact (mul_le_mul_of_nonneg_right (h r w) (norm_nonneg _)).trans
    ((radial_bound b₀).trans (m r w))

end

/-! ## The elapsed-time estimate at every positive distance from the left face -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}

variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {D C K R w : ℝ}

/-- Multiply by elapsed time to remove any boundary-layer term at the initial face. -/
theorem cutoff_d (k : HasDerivWithinAt u (v t - R • u t) (Icc a b) t) (w : ℝ) :
    HasDerivWithinAt (fun s => (w*(s-a)) • u s)
      (((w*(t-a)) • v t + w • u t) - R • ((w*(t-a)) • u t)) (Icc a b) t := by
  have d : HasDerivAt (fun s => w * (s-a)) (w*1) t :=
    ((hasDerivAt_id' t).sub_const a).const_mul w
  apply (d.hasDerivWithinAt.smul k).congr_deriv
  module

theorem cutoff_bound (p : a < c) (r : 0 < D) (m : 0 ≤ R) (j : 0 ≤ w)
    (h : ∀ s ∈ Icc a b, D ≤ α s)
    (k : ∀ s ∈ Icc a b, HasDerivWithinAt u (v s - (α s * R) • u s) (Icc a b) s)
    (e : ∀ s ∈ Icc a b, w * ‖u s‖ ≤ K)
    (f : ∀ s ∈ Icc a b, w * ‖v s‖ ≤ C) (q : t ∈ Icc c b) :
    w * (R * ‖u t‖) ≤ ((b-a) * C + K) / (D * (c-a)) := by
  have y : t ∈ Icc a b := Icc_subset_Icc p.le le_rfl q
  have b₀ (s) (z : s ∈ Icc a b) : ‖(w*(s-a)) • v s + w • u s‖ ≤ (b-a)*C+K := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg j,
      Real.norm_of_nonneg (mul_nonneg j (sub_nonneg.mpr z.1)),mul_comm w (s-a),mul_assoc]
    exact add_le_add (mul_le_mul (sub_le_sub z.2 le_rfl) (f s z)
      (mul_nonneg j (norm_nonneg _)) (sub_nonneg.mpr (z.1.trans z.2))) (e s z)
  have v₀ := damping_bound (u:=fun s => (w*(s-a)) • u s)
    (v:=fun s => (w*(s-a)) • v s + w • u s) (α:=fun s => α s * R)
    (by simp) (mul_nonneg r.le m)
    (fun s z => mul_le_mul_of_nonneg_right (h s z) m)
    (fun s z => cutoff_d (v:=v) (k s z) w) b₀ y
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg j (sub_nonneg.mpr y.1))] at v₀
  rw [le_div_iff₀ (mul_pos r (sub_pos.mpr p))]
  calc
    _ = D*R*(w*(c-a)*‖u t‖) := by ring
    _ ≤ D*R*(w*(t-a)*‖u t‖) := by gcongr; exact q.1
    _ ≤ _ := v₀

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.cf_time
#print axioms MigrationGeometry.Carrier.Smoothing.cf_four
#print axioms MigrationGeometry.Carrier.Smoothing.damping_bound
#print axioms MigrationGeometry.Carrier.Smoothing.cutoff_bound
