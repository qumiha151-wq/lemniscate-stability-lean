import Migration.Carrier.TimeFourier.FastSpectrum
import Migration.Carrier.Pulse.FastProfiles

/-! # Time Fourier densities for the physical fast pulse and both residuals -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeFourier

section
open Pulse
variable {ε α N l t : ℝ} {f : Profile} {w : ℝ → ℝ} {k : ℕ}

def fastPath (f : Profile) (l N q r : ℝ) := f l N (r/N^2) q
def data (k : ℕ) (α : ℝ) (f : Profile) (l N q : ℝ) := spectrum k α N (fastPath f l N q)

/-- A fixed density with pointwise recovery, valid at both endpoints of the weight interval. -/
def Recovers (k : ℕ) (α : ℝ) (f : Profile) (l N : ℝ) : Prop :=
  ∀ q, Continuous (data k α f l N q) ∧ Integrable (data k α f l N q) ∧
    ∀ t : ℝ, t≤0 → inverse (data k α f l N q) t = ↑(damp α t * f l N t q)

theorem uniform (h : Fast ε w f) : ∃ C : ℕ → ℝ, (∀ j, 0<C j) ∧
    ∀ l : ℝ, |l|≤ε/2 → ∀ N : ℝ, 2≤N → ∀ q,
      Bounds C (|l| * w N) (fastPath f l N q) := by
  unfold Fast at h
  choose C c b using h
  refine ⟨C,c,fun l hl N n q => ?_⟩
  have u := b 0 l hl N n q
  have v := (abs_nonneg _).trans (u.2 0 le_rfl)
  rw [zero_div,exp_zero,mul_one,mul_assoc] at v
  refine ⟨c,nonneg_of_mul_nonneg_right v (c 0),u.1,fun j x a => ?_⟩
  rw [←mul_assoc]
  exact (b j l hl N n q).2 x a

theorem recovery (h : Fast ε w f) (e : 1≤k) (a : α∈Icc 0 (1/2))
    (b : |l|≤ε/2) (n : 2≤N) : Recovers k α f l N := by
  obtain ⟨_,_,u⟩ := uniform h
  intro q
  obtain ⟨v,i,z⟩ := (u l b N n q).representation a n e
  refine ⟨v,i,fun t ht => ?_⟩
  have p : 0<N := by linarith
  rw [data,z _ ht,fastPath,mul_div_cancel_left₀ _ (by positivity)]

end

/-! ## Application to every physical fast field and both true errors in (4.12) -/

section
open Pulse
variable {ε α N l t : ℝ} {f : Profile} {w : ℝ → ℝ} {k : ℕ}

/-- A uniform upper bound in the time class of order ℓ, with the explicit
density and the same constant for all allowed amplitudes, frequencies and weights. -/
def Estimate (ε : ℝ) (k ℓ : ℕ) (v : ℝ → ℝ) (f : Profile) : Prop :=
  ∃ B : ℝ, 0<B ∧ ∀ α ∈ Icc (0:ℝ) (1/2), ∀ l : ℝ, |l|≤ε/2 → ∀ N : ℝ, 2≤N →
    Recovers k α f l N ∧ ∀ q ξ : ℝ, ‖data k α f l N q ξ‖ ≤
      B * |l| * v N * (μ ξ ^ ℓ * envelope k N ξ)

theorem type_zero (h : Fast ε w f) (e : 1≤k) : Estimate ε k 0 w f := by
  obtain ⟨C,c,u⟩ := uniform h
  refine ⟨constant C k,constant_pos c k,fun α a l b N n =>
    ⟨recovery h e a b n,fun q ξ => ?_⟩⟩
  rw [pow_zero,one_mul,mul_assoc (constant C k) |l|]
  exact ((u l b N n q).spectral a n k ξ).1

theorem type_one {v : ℝ → ℝ} (h : Fast ε w f) (e : 1≤k)
    (r : ∀ N : ℝ, 2≤N → w N / N = v N) : Estimate ε k 1 v f := by
  obtain ⟨C,c,u⟩ := uniform h
  refine ⟨constant C k,constant_pos c k,fun α a l b N n =>
    ⟨recovery h e a b n,fun q ξ => ?_⟩⟩
  apply (((u l b N n q).spectral a n k ξ).2).trans_eq
  rw [pow_one,←r N n]
  ring

/-- The powers in (4.12), keeping the stronger height estimate and the metric correction. -/
structure PulseEstimates (F : Family) (k : ℕ) : Prop where
  height : Estimate F.ε k 0 (fun N => N⁻¹) F.y
  slope : Estimate F.ε k 0 (fun _ => 1) F.z
  strain : Estimate F.ε k 0 (fun _ => 1) F.B
  density : Estimate F.ε k 0 (fun _ => 1) F.V
  metric : Estimate F.ε k 0 (fun _ => 1) (fun l N t q => F.D l N t q - 1)
  slope_derivative : Estimate F.ε k 1 (fun _ => 1) F.zq
  current : Estimate F.ε k 1 (fun _ => 1) F.I
  height_error : Estimate F.ε k 1 (fun N => N⁻¹^2) F.heightError
  mass_error : Estimate F.ε k 0 (fun N => N⁻¹^2) F.massError

theorem pulse_estimates (F : Family) (e : 1≤k) : PulseEstimates F k := by
  have r (N : ℝ) (n : 2≤N) : id N / N = 1 := div_self (show N ≠ 0 by linarith)
  exact ⟨type_zero F.fast_y e,type_zero F.fast_z e,type_zero F.fast_B e,
    type_zero F.fast_V e,type_zero F.fast_D e,type_one F.fast_zq e r,
    type_one F.fast_I e r,type_one F.fast_E e (fun _ _ => by rw [div_eq_mul_inv,pow_two]),
    type_zero F.fast_P e⟩

end

/-! ## Joint continuity of the angular-frequency density for spatially continuous profiles -/

section
open Pulse
variable {ε α N l t : ℝ} {f : Profile} {w : ℝ → ℝ} {k : ℕ}

theorem signal_continuous (α N l t : ℝ) (k : ℕ)
    (d : ∀ u : ℝ, u≤0 → Continuous (f l N u)) :
    Continuous (fun q => signal k α N (fastPath f l N q) t) := by
  have c (r : ℝ) (h : r≤0) : Continuous (fun q => fastPath f l N q r) :=
    d _ (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg N))
  simp only [signal,wave,jet,iteratedDerivWithin_zero]
  apply Complex.continuous_ofReal.comp
  apply continuous_const.mul
  rcases le_or_gt (N^2*t) 0 with h|h
  · simp only [past h]
    exact c _ h
  · simp only [future (Nat.zero_le _) h.le,reflected]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (c _ ((goes_back h.le i).trans (neg_nonpos.mpr h.le)))

theorem data_continuous (h : Fast ε w f) (a : α∈Icc 0 (1/2)) (b : |l|≤ε/2) (n : 2≤N)
    (d : ∀ t : ℝ, t≤0 → Continuous (f l N t)) (k : ℕ) :
    Continuous (fun z : ℝ × ℝ => data k α f l N z.2 z.1) := by
  obtain ⟨C,_,u⟩ := uniform h
  have p : 0<N := by linarith
  simp only [data,spectrum,formula]
  apply continuous_of_dominated (bound:=fun t =>
    cost (k+2) 0 * (C 0 * (|l| * w N)) * tail N t)
  · intro z
    exact (kernel_integrable ((u l b N n z.2).integrable a n (by omega)) _).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul,kernel_norm,one_mul]
    exact (u l b N n z.2).wave_bound a n _ _ t
  · exact (tail_mass p).1.const_mul _
  · refine Eventually.of_forall fun t => ?_
    exact (show Continuous (fun z : ℝ × ℝ => kernel z.1 t) by unfold kernel; fun_prop).mul
      ((signal_continuous α N l t k d).comp continuous_snd)

end

end TimeFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeFourier.uniform
#print axioms MigrationGeometry.Carrier.TimeFourier.recovery
#print axioms MigrationGeometry.Carrier.TimeFourier.pulse_estimates
#print axioms MigrationGeometry.Carrier.TimeFourier.data_continuous
