import Migration.Carrier.Frequency.CellTone
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Space and time decay for Fourier series of bounded continuous paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}

abbrev Line := ℝ →ᵇ ℂ
abbrev Waves := lp (fun _ : ℤ => Line) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def place (n : ℤ) : Line →L[ℝ] Waves :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℤ => Line) 1 n

theorem place_norm (n : ℤ) (f : Line) : ‖place n f‖ = ‖f‖ :=
  lp.norm_single (E:=fun _ : ℤ => Line) (by norm_num : (0:ENNReal)<1) n f

theorem place_eq (n : ℤ) (f : Line) : place n f n = f :=
  lp.single_apply_self _ _ _

theorem place_ne (i : m ≠ n) (f : Line) : place n f m = 0 :=
  Pi.single_eq_of_ne i _

theorem absolute (u : Waves) : Summable fun n => ‖u n‖ := by
  simpa using (lp.memℓp u).summable (by norm_num : 0 < (1:ENNReal).toReal)

theorem norm_sum (u : Waves) : ∑' n, ‖u n‖ = ‖u‖ := by
  simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal) u).symm

omit [NormedSpace ℝ E] in
theorem sum_bound (u : Waves) {F : ℤ → E} (h : ∀ n, ‖F n‖ ≤ a * ‖u n‖) :
    Summable F ∧ ‖∑' n, F n‖ ≤ a * ‖u‖ := by
  have z := (absolute u).mul_left a
  have b := z.of_norm_bounded h
  have t := z.of_nonneg_of_le (fun _ => norm_nonneg _) h
  refine ⟨b,(norm_tsum_le_tsum_norm t).trans ?_⟩
  have y := t.tsum_le_tsum h z
  rwa [tsum_mul_left,norm_sum] at y

/-- Assemble an operator from its actions on individual frequency lines. -/
def assemble (T : ℤ → Line →L[ℝ] E) (a : ℝ) (h : ∀ n f, ‖T n f‖ ≤ a*‖f‖) :
    Waves →L[ℝ] E := by
  let f := fun u : Waves => ∑' n, T n (u n)
  have s (u : Waves) : Summable (fun n => T n (u n)) := (sum_bound u (fun n => h n _)).1
  let L : Waves →ₗ[ℝ] E :=
    { toFun := f
      map_add' := by
        intro u v
        simp only [f,lp.coeFn_add,Pi.add_apply,map_add,(s u).tsum_add (s v)]
      map_smul' := by
        intro c u
        simp only [f,lp.coeFn_smul,Pi.smul_apply,map_smul,RingHom.id_apply]
        exact ((s u).hasSum.const_smul c).tsum_eq }
  exact L.mkContinuous a (fun u => (sum_bound u (fun n => h n _)).2)

theorem assemble_sum (T : ℤ → Line →L[ℝ] E) (a : ℝ) (h : ∀ n f, ‖T n f‖ ≤ a*‖f‖)
    (u : Waves) : HasSum (fun n => T n (u n)) (assemble T a h u) :=
  (sum_bound u (fun n => h n _)).1.hasSum

theorem assemble_place (T : ℤ → Line →L[ℝ] E) (a : ℝ) (h : ∀ n f, ‖T n f‖ ≤ a*‖f‖)
    (n : ℤ) (f : Line) : assemble T a h (place n f) = T n f := by
  rw [← (assemble_sum T a h (place n f)).tsum_eq,tsum_eq_single n,place_eq]
  intro m i
  rw [place_ne i,map_zero]

end

/-! ## Space and time weights on a half-line -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def fall (t : ℝ) := Real.exp (-(max t 0)/2)
def strip (n : ℤ) := Real.exp (-|(n:ℝ)|)
def ξ (n : ℤ) : ℂ := n*Complex.I

theorem fall_pos (t : ℝ) : 0 < fall t := Real.exp_pos _

theorem fall_le (t : ℝ) : fall t ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right ..)) zero_le_two)

theorem fall_eq (ht : 0 ≤ t) : fall t = Real.exp (-t/2) := by rw [fall,max_eq_left ht]

theorem fall_cont : Continuous fall := by unfold fall; fun_prop

theorem strip_pos (n : ℤ) : 0 < strip n := Real.exp_pos _

theorem strip_mul (n m : ℤ) : strip n * strip m ≤ strip (n+m) := by
  simp only [strip,←Real.exp_add,Int.cast_add,Real.exp_le_exp]
  linarith only [abs_add_le (n:ℝ) (m:ℝ)]

theorem strip_neg (n : ℤ) : strip (-n) = strip n := by simp [strip]

theorem ξ_norm (n : ℤ) : ‖ξ n‖ = |(n:ℝ)| := by
  rw [ξ,norm_mul,Complex.norm_I,mul_one,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]

theorem strip_gain (n : ℤ) (j : ℕ) : strip n * ‖ξ n‖^j ≤ j.factorial := by
  rw [strip,ξ_norm,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ (by positivity : (0:ℝ)<j.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (abs_nonneg _) _)

def carrier (n : ℤ) (j : ℕ) (t x : ℝ) : ℂ :=
  (fall t:ℂ)*(strip n:ℂ)*ξ n^j*Frequency.tone n x

theorem carrier_bound (n : ℤ) (j : ℕ) (t x : ℝ) :
    ‖carrier n j t x‖ ≤ fall t * j.factorial := by
  rw [carrier,norm_mul,Frequency.tone_norm,mul_one,norm_mul,norm_mul,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (fall_pos _).le,
    Real.norm_of_nonneg (strip_pos _).le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (strip_gain n j) (fall_pos t).le

theorem carrier_rate (n : ℤ) (j : ℕ) (t x : ℝ) :
    HasDerivAt (carrier n j t) (carrier n (j+1) t x) x := by
  apply ((Frequency.tone_deriv n x).const_mul ((fall t:ℂ)*(strip n:ℂ)*ξ n^j)).congr_deriv
  rw [carrier,ξ,Complex.ofReal_intCast,pow_succ]
  ring

def mono (n : ℤ) (j : ℕ) (t x : ℝ) : Line →L[ℝ] ℂ :=
  carrier n j t x • BoundedContinuousFunction.evalCLM ℝ t

theorem mono_apply (n : ℤ) (j : ℕ) (t x : ℝ) (f : Line) :
    mono n j t x f = carrier n j t x * f t := rfl

theorem mono_bound (j : ℕ) (t x : ℝ) (n : ℤ) (f : Line) :
    ‖mono n j t x f‖ ≤ fall t * j.factorial * ‖f‖ := by
  rw [mono_apply,norm_mul]
  exact mul_le_mul (carrier_bound ..) (f.norm_coe_le_norm t) (norm_nonneg _)
    (mul_nonneg (fall_pos t).le (by positivity))

end

/-! ## Spatial smoothness to all orders with a common decay factor -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def read (j : ℕ) (t x : ℝ) : Waves →L[ℝ] ℂ :=
  assemble (fun n => mono n j t x) _ (mono_bound j t x)

def jet (j : ℕ) (t x : ℝ) : Waves →L[ℝ] ℝ :=
  Complex.reCLM.comp (read j t x)

abbrev view := jet 0

theorem jet_eq (j : ℕ) (t x : ℝ) (u : Waves) : jet j t x u = (read j t x u).re := rfl

theorem read_sum (j : ℕ) (t x : ℝ) (u : Waves) :
    HasSum (fun n => carrier n j t x * u n t) (read j t x u) :=
  assemble_sum (fun n => mono n j t x) _ (mono_bound j t x) u

theorem read_place (n : ℤ) (j : ℕ) (t x : ℝ) (f : Line) :
    read j t x (place n f) = carrier n j t x * f t :=
  assemble_place (fun n => mono n j t x) _ (mono_bound j t x) n f

theorem read_bound (j : ℕ) (t x : ℝ) (u : Waves) :
    ‖read j t x u‖ ≤ fall t * j.factorial * ‖u‖ :=
  (sum_bound u (fun n => mono_bound j t x n (u n))).2

theorem jet_bound (j : ℕ) (t x : ℝ) (u : Waves) :
    |jet j t x u| ≤ fall t * j.factorial * ‖u‖ :=
  (Complex.abs_re_le_norm _).trans (read_bound ..)

theorem view_bound (t x : ℝ) (u : Waves) : |view t x u| ≤ fall t * ‖u‖ := by
  simpa only [Nat.factorial_zero,Nat.cast_one,mul_one] using jet_bound 0 t x u

theorem read_periodic (j : ℕ) (t : ℝ) (u : Waves) :
    Function.Periodic (fun x => read j t x u) (2*π) := by
  intro x
  apply (read_sum j t (x+2*π) u).unique
  apply (read_sum j t x u).congr_fun
  intro n
  rw [carrier,carrier,Frequency.tone_shift,Frequency.tone_cycle,mul_one]

theorem read_cont (j : ℕ) (u : Waves) : Continuous (fun z : ℝ × ℝ => read j z.1 z.2 u) := by
  have h : Continuous (fun z : ℝ×ℝ => ∑' n, carrier n j z.1 z.2 * u n z.1) := by
    apply continuous_tsum _ ((absolute u).mul_left (j.factorial:ℝ))
    · intro n z
      apply (mono_bound j z.1 z.2 n (u n)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (fall_le _)) (norm_nonneg _)
    intro n
    have d : Continuous (Frequency.tone n) := continuous_iff_continuousAt.mpr fun x =>
      (Frequency.tone_deriv n x).continuousAt
    exact ((((Complex.continuous_ofReal.comp (fall_cont.comp continuous_fst)).mul
      continuous_const).mul continuous_const).mul (d.comp continuous_snd)).mul
        ((u n).continuous.comp continuous_fst)
  exact h.congr fun _ => (read_sum ..).tsum_eq

theorem read_deriv (j : ℕ) (t x : ℝ) (u : Waves) :
    HasDerivAt (fun y => read j t y u) (read (j+1) t x u) x := by
  have d := hasDerivAt_tsum (g:=fun n y => carrier n j t y * u n t)
    (g':=fun n y => carrier n (j+1) t y * u n t)
    ((absolute u).mul_left (fall t * (j+1).factorial))
    (fun n y => (carrier_rate n j t y).mul_const _) (fun n y => mono_bound _ _ _ n (u n))
    (read_sum j t 0 u).summable x
  rw [(read_sum (j+1) t x u).tsum_eq] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun y => (read_sum j t y u).tsum_eq.symm)

theorem jet_deriv (j : ℕ) (t x : ℝ) (u : Waves) :
    HasDerivAt (fun y => jet j t y u) (jet (j+1) t x u) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (read_deriv ..)

theorem view_jet (j : ℕ) (t : ℝ) (u : Waves) :
    iteratedDeriv j (fun y => view t y u) = fun y => jet j t y u := by
  induction j with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun y => (jet_deriv j t y u).deriv

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.assemble_sum
#print axioms MigrationGeometry.Carrier.WaveFlow.assemble_place
#print axioms MigrationGeometry.Carrier.WaveFlow.strip_gain
#print axioms MigrationGeometry.Carrier.WaveFlow.carrier_rate
#print axioms MigrationGeometry.Carrier.WaveFlow.mono_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.view_jet
#print axioms MigrationGeometry.Carrier.WaveFlow.jet_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.read_cont
