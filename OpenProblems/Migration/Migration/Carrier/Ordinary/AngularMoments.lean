import Migration.Carrier.Ordinary.AngularStep

/-! # Smooth spatial slices and their time equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.AngularReality RestartDuhamel.Weighted
open scoped NNReal
variable {h m t r s : ℝ} {hh : 0 < h} {x y : Spectrum h} {d : Data}
  {n : ℤ} {k j : ℕ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

private theorem weight_step (n : ℤ) : 1+|(n:ℝ)|≤3*(1+fourthWeight n) := by
  have hn : 0<1+(n:ℝ)^2 := by positivity
  have fw : 0≤fourthWeight n := by unfold fourthWeight; positivity
  have square : (n:ℝ)^2-1≤fourthWeight n := (le_div_iff₀ hn).mpr (by nlinarith)
  nlinarith [sq_nonneg (|(n:ℝ)|-1/2),sq_abs (n:ℝ)]

private theorem modal_bound (hh : 0<h) (m : ℝ) (d : Data) (x : Spectrum h)
    (fixed : stepMap hh m d x=x) (n : ℤ) :
    fourthWeight n*‖x n‖≤fourthWeight n*‖d n‖+‖forcing m x n‖ := by
  have fw : 0≤fourthWeight n := by unfold fourthWeight; positivity
  have heatcap : ‖heat h d n‖≤‖d n‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖(Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ)*d n‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property.1) (by positivity)))
  have eq : x n=heat h d n+(1+(n:ℝ)^2) • pathMode hh.le n (forcing m x n) :=
    congrArg (fun z : Spectrum h => z n) fixed.symm
  have res := fourth_mode_gain hh (n:ℝ) (forcing m x n)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at res
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) fw).trans
  rw [mul_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_assoc,
    show fourthWeight n*(1+(n:ℝ)^2)=(n:ℝ)^4 from div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left heatcap fw) res

theorem all_orders (hh : 0<h) (m : ℝ) (d : Data) (x : Spectrum h)
    (init : ∀ j, Summable (fun n => Weighted.weight j n*‖d n‖)) (fixed : stepMap hh m d x=x) :
    ∀ j, HasMoment j x := by
  intro j
  induction j with
  | zero => simpa [HasMoment,Weighted.weight] using abs_summable x
  | succ j ih =>
    have rhs := moments m ih
    have data : Summable (fun n => Weighted.weight j n*(fourthWeight n*‖d n‖)) := by
      apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Weighted.weight_nonneg ..) (mul_nonneg
        (show 0≤fourthWeight n by unfold fourthWeight; positivity) (norm_nonneg _))) _ (init (j+2))
      intro n
      have f : fourthWeight n≤(1+|(n:ℝ)|)^2 := by
        have fn : fourthWeight n≤(n:ℝ)^2 := (div_le_iff₀ (show 0<1+(n:ℝ)^2 from by positivity)).mpr
          (by nlinarith [sq_nonneg (n:ℝ)])
        nlinarith [sq_abs (n:ℝ),abs_nonneg (n:ℝ)]
      calc
        _ ≤ Weighted.weight j n*((1+|(n:ℝ)|)^2*‖d n‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f (norm_nonneg _)) (Weighted.weight_nonneg ..)
        _ = _ := by rw [Weighted.weight,Weighted.weight,pow_add,mul_assoc]
    have all := (Summable.add (Summable.add ih data) rhs).mul_left 3
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Weighted.weight_nonneg ..) (norm_nonneg _)) _ all
    intro n
    have a := mul_le_mul_of_nonneg_right (weight_step n) (norm_nonneg (x n))
    have b := modal_bound hh m d x fixed n
    change Weighted.weight (j+1) n*‖x n‖≤3*(Weighted.weight j n*‖x n‖+Weighted.weight j n*(fourthWeight n*‖d n‖)+Weighted.weight j n*‖forcing m x n‖)
    have small : (1+|(n:ℝ)|)*‖x n‖≤3*(‖x n‖+fourthWeight n*‖d n‖+‖forcing m x n‖) := by linarith
    calc
      _ = Weighted.weight j n*((1+|(n:ℝ)|)*‖x n‖) := by rw [Weighted.weight,Weighted.weight,pow_succ,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left small (Weighted.weight_nonneg j n)
      _ = _ := by ring

theorem fourth_modes (hh : 0 < h) (m : ℝ) (d : Data) (x : Spectrum h)
    (init : Summable (fun n : ℤ => fourthWeight n*‖d n‖)) (fixed : stepMap hh m d x = x) :
    ∃ y : Spectrum h, ∀ n, y n = fourthWeight n • x n := by
  have hs : Summable (fun n : ℤ => ‖fourthWeight n • x n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (init.add (abs_summable (forcing m x)))
    intro n
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ fourthWeight n by
      unfold fourthWeight; positivity)]
    exact modal_bound hh m d x fixed n
  refine ⟨⟨fun n => fourthWeight n • x n,memℓp_gen ?_⟩,fun _ => rfl⟩
  simpa only [ENNReal.toReal_one,Real.rpow_one] using hs

end

/-! ## Differentiate the mild evolution of the periodic angle component -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.AngularReality RestartDuhamel.Weighted
open scoped NNReal
variable {h m t r s : ℝ} {hh : 0 < h} {x y : Spectrum h} {d : Data}
  {n : ℤ} {k j : ℕ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open RestartDuhamel.Field
private theorem modal_rate (hh : 0<h) (m : ℝ) (d : Data) (x y : Spectrum h) (fixed : stepMap hh m d x=x)
    (fourth : ∀ n, y n = fourthWeight n • x n) (n : ℤ) {t : ℝ} (ht : t∈Ioo 0 h) :
    let P := projIcc 0 h hh.le
    HasDerivAt (fun s => angleSpectrum x n (P s)) ((forcing m x-y) n (P t)) t := by
  let P := projIcc 0 h hh.le
  let F := forcing m x
  let w := 1+(n:ℝ)^2
  let heatPart := fun s : ℝ => (Real.exp (-s*(n:ℝ)^4):ℂ)*d n
  let U := RestartDuhamel.mode (n:ℝ) (IccExtend hh.le (F n))
  have e (s : ℝ) (hs : s ∈ Ioo 0 h) : x n (P s) = heatPart s + (w:ℂ)*U s := by
    have eq := congrArg (fun z : Spectrum h => z n (P s)) fixed.symm
    change x n (P s)=(Real.exp (-(P s:ℝ)*(n:ℝ)^4):ℂ)*d n+(w:ℂ)*U (P s) at eq
    simpa only [P,projIcc_of_mem hh.le (Ioo_subset_Icc_self hs)] using eq
  have hd : HasDerivAt heatPart (-((n:ℂ)^4)*heatPart t) t := by
    apply (((((hasDerivAt_id t).neg.mul_const ((n:ℝ)^4)).exp).ofReal_comp).mul_const (d n)).congr_deriv
    dsimp [heatPart]
    push_cast
    ring
  have du := mode_deriv (n:ℝ) (f:=IccExtend hh.le (F n)) (continuous_IccExtend_iff.mpr (F n).continuous) t
  have Uder : HasDerivAt U (F n (P t)-((n:ℂ)^4)*U t) t := by
    simpa only [U,P,IccExtend,Function.comp_apply,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_intCast] using du
  have rep : (fun s => angleSpectrum x n (P s)) =ᶠ[𝓝 t]
      (fun s => plainSymbol n*(heatPart s + (w:ℂ)*U s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    change plainSymbol n*x n (P s)=_
    rw [e s hs]
  apply (((hd.add (Uder.const_mul (w:ℂ))).const_mul (plainSymbol n)).congr_of_eventuallyEq rep).congr_deriv
  change plainSymbol n*(-(n:ℂ)^4*heatPart t+(w:ℂ)*(F n (P t)-(n:ℂ)^4*U t)) = F n (P t)-y n (P t)
  have ey : y n (P t) = (fourthWeight n:ℂ)*x n (P t) := by rw [fourth];rfl
  rw [ey,e t ht]
  have nz : (1+(n:ℝ)^2 : ℝ) ≠ 0 := by positivity
  have nz' : (1+(n:ℂ)^2 : ℂ) ≠ 0 := by exact_mod_cast nz
  unfold plainSymbol fourthWeight w
  push_cast
  field_simp [nz']
  ring

/-- The real-time derivative of the full reconstructed Fourier series follows
from the mild fixed point, including the nonlinear forcing at each spatial label. -/
theorem time_derivative (hh : 0<h) (m : ℝ) (d : Data) (x y : Spectrum h) (fixed : stepMap hh m d x=x)
    (fourth : ∀ n, y n = fourthWeight n • x n) {t : ℝ} (ht : t∈Ioo 0 h) (s : ℝ) :
    let P := projIcc 0 h hh.le
    HasDerivAt (fun z => AngularReality.reconstructedAngle x (P z) s) (field (forcing m x-y) (P t) s) t := by
  let P := projIcc 0 h hh.le
  have derivTerm (n : ℤ) (z : ℝ) (hz : z∈Ioo 0 h) :
      HasDerivAt (fun u => term (angleSpectrum x) (P u) s n) (term (forcing m x-y) (P z) s n) z :=
    (modal_rate hh m d x y fixed fourth n hz).mul_const (Field.wave n s)
  have dsum := hasDerivAt_tsum_of_isPreconnected (abs_summable (forcing m x-y))
    isOpen_Ioo isPreconnected_Ioo derivTerm (fun n z _ => term_le _ (P z) s n) ht
    (term_summable (angleSpectrum x) (P t) s).of_norm ht
  change HasDerivAt (fun z => field (angleSpectrum x) (P z) s) (field (forcing m x-y) (P t) s) t at dsum
  simpa only [angle_field] using dsum

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.all_orders
#print axioms MigrationGeometry.Carrier.Ordinary.fourth_modes
#print axioms MigrationGeometry.Carrier.Ordinary.time_derivative
