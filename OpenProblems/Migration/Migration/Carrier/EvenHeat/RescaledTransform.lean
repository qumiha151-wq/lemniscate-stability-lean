import Migration.Carrier.EvenHeat.EvenOffTurns

/-! # Fourier dilation and adjacent differences for uniformly compact smooth families -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace EvenHeat

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}

def slice (F : ℝ × ℝ → ℂ) (ρ x : ℝ) := F (ρ,x)
def vertical (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := fderiv ℝ F p (0,1)

structure CompactFamily (R : ℝ) (F : ℝ × ℝ → ℂ) : Prop where
  pos : 0<R
  smooth : ContDiff ℝ ∞ F
  outside : ∀ ρ x, R < |x| → F (ρ,x)=0

namespace CompactFamily

theorem deriv (h : CompactFamily R F) (ρ x : ℝ) :
    HasDerivAt (slice F ρ) (slice (vertical F) ρ x) x := by
  have g := (hasDerivAt_const x ρ).prodMk (hasDerivAt_id' x)
  exact ((contDiff_infty_iff_fderiv.mp h.smooth).1 _).hasFDerivAt.comp_hasDerivAt x g

theorem next (h : CompactFamily R F) : CompactFamily R (vertical F) := by
  refine ⟨h.pos,(contDiff_infty_iff_fderiv.mp h.smooth).2.clm_apply contDiff_const,
    fun ρ x hx => ?_⟩
  have e : slice F ρ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(continuous_abs.continuousAt (x:=x)).eventually (lt_mem_nhds hx)]
      with y hy
    exact h.outside ρ _ hy
  exact (h.deriv ρ x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq e)

theorem integrable (h : CompactFamily R F) (ρ : ℝ) : Integrable (slice F ρ) := by
  have c : Continuous (slice F ρ) := h.smooth.continuous.comp
    (continuous_const.prodMk continuous_id)
  apply (c.integrableOn_Icc (a:= -R) (b:=R)).integrable_of_forall_notMem_eq_zero
  intro x hx
  exact h.outside ρ x (lt_of_not_ge (mt abs_le.mp hx))

theorem direct (h : CompactFamily R F) :
    ∃ C : ℝ, 0<C ∧ ∀ ρ∈Set.Icc (0:ℝ) 1, ∀ ξ, ‖transform (slice F ρ) ξ‖ ≤ C := by
  obtain ⟨D,b⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=-R) (b:=R))).exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  have p := h.pos
  refine ⟨(|D|+1) * |R - -R|,mul_pos (by positivity) (abs_pos.mpr (by linarith)),fun ρ u ξ => ?_⟩
  have z (x : ℝ) (a : x∉Set.Icc (-R) R) : ‖slice F ρ x‖ = 0 := by
    rw [slice,h.outside ρ x (lt_of_not_ge (mt abs_le.mp a)),norm_zero]
  apply (norm_transform _ _).trans
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero z,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (show -R≤R by linarith)]
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le (show -R≤R by linarith)]
  intro x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact (b (ρ,x) ⟨u,Ioc_subset_Icc_self hx⟩).trans (by linarith [le_abs_self D])

end CompactFamily

end

/-! ## All-order Fourier decay and exact dilation for a compact scaled family -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}
namespace CompactFamily

theorem frequency (h : CompactFamily R F) (ρ ξ : ℝ) :
    |ξ| * ‖transform (slice F ρ) ξ‖ = ‖transform (slice (vertical F) ρ) ξ‖ := by
  have w := shifted (N:=1) (α:=0) (h.integrable ρ) (h.next.integrable ρ)
    (fun x => by simpa using h.deriv ρ x) ξ
  simpa only [Complex.ofReal_zero,add_zero,Complex.ofReal_one,one_pow,one_mul,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using congrArg norm w

theorem decay (h : CompactFamily R F) (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ ρ∈Set.Icc (0:ℝ) 1, ∀ ξ, (1+|ξ|)^m * ‖transform (slice F ρ) ξ‖ ≤ C := by
  induction m generalizing F with
  | zero => simpa only [pow_zero,one_mul] using h.direct
  | succ m ih =>
    obtain ⟨A,p,u⟩ := ih h
    obtain ⟨B,q,v⟩ := ih h.next
    refine ⟨A+B,add_pos p q,fun ρ r ξ => ?_⟩
    rw [pow_succ,mul_assoc,add_mul,one_mul,h.frequency,mul_add]
    exact add_le_add (u ρ r ξ) (v ρ r ξ)

theorem scaled_wave (r : 0<ρ) (n : ℤ) (q : ℝ) :
    wave (-n) q = kernel (ρ*(2*n)) (q/ρ) := by
  unfold wave phase kernel
  rw [Int.cast_neg,show 2*(-(n:ℝ))*q=-(q/ρ)*(ρ*(2*n)) by field_simp]

theorem scaled_coeff (h : CompactFamily R F) (r : 0<ρ) (b : ρ*R≤π/2)
    {z : ℂ} (e : ∀ q∈Set.Icc (-(π/2)) (π/2), f q = z * slice F ρ (q/ρ)) (n : ℤ) :
    cf f n = (π:ℂ)⁻¹ * (z * ((ρ:ℂ) * transform (slice F ρ) (ρ*(2*n)))) := by
  let g (x : ℝ) := kernel (ρ*(2*n)) x * slice F ρ x
  have v : ∀ q∉Set.Icc (-(π/2)) (π/2), g (q/ρ)=0 := by
    intro q a
    have k : R < |q/ρ| := by
      rw [abs_div,abs_of_pos r,lt_div_iff₀ r]
      have y := lt_of_not_ge (mt abs_le.mp a)
      linarith
    dsimp only [g]
    rw [slice,h.outside ρ _ k,mul_zero]
  rw [cf,intervalIntegral.integral_of_le span_pos.le,←integral_Icc_eq_integral_Ioc]
  congr 1
  have z₁ : Set.EqOn (fun q => wave (-n) q * f q) (fun q => z * g (q/ρ))
      (Set.Icc (-(π/2)) (π/2)) := by
    intro q j
    dsimp only [g]
    rw [e q j,scaled_wave r,mul_left_comm]
  rw [setIntegral_congr_fun measurableSet_Icc z₁,integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero v,Measure.integral_comp_div,
    abs_of_pos r,Complex.real_smul,formula]

end CompactFamily

end

/-! ## An adjacent coefficient difference inserts one vanishing spatial factor -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}

def gap (q : ℝ) := wave (-1) q - 1
def shiftedField (f : ℝ → ℂ) (j : ℕ) (q : ℝ) := gap q ^ j * f q

theorem wave_add (n m : ℤ) (q : ℝ) : wave (n+m) q = wave n q * wave m q := by
  unfold wave phase
  rw [←Complex.exp_add]
  push_cast
  ring_nf

theorem gap_cont : Continuous gap := (wave_cont _).sub continuous_const

theorem shifted_cont (c : Continuous f) (j : ℕ) :
    Continuous (shiftedField f j) := (gap_cont.pow _).mul c

theorem adjacent (c : Continuous f) (n : ℤ) :
    cf f (n+1)-cf f n = cf (shiftedField f 1) n := by
  have a (y : ℤ) : Continuous (fun q => wave y q * f q) := (wave_cont _).mul c
  rw [cf,cf,cf,←mul_sub,←intervalIntegral.integral_sub
    ((a _).intervalIntegrable _ _) ((a _).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  simp only [neg_add,wave_add,shiftedField,pow_one,gap]
  ring

theorem diff_cf (c : Continuous f) (j i : ℕ) :
    (diff 1)^[j] (fun i : ℕ => cf f (i+1)) i = cf (shiftedField f j) (i+1) := by
  induction j generalizing i with
  | zero =>
    have e : shiftedField f 0 = f := by funext q; simp [shiftedField]
    rw [e]; rfl
  | succ j ih =>
    have e : shiftedField (shiftedField f j) 1 = shiftedField f (j+1) := by
      funext q; simp only [shiftedField,pow_succ',pow_zero,one_mul,mul_assoc]
    rw [Function.iterate_succ_apply',diff,shift,Complex.ofReal_one,one_mul,ih,ih,
      Nat.cast_add,Nat.cast_one,adjacent (shifted_cont c j),e]

theorem Regular.diff_coeff (d : Regular u) (j i : ℕ) :
    (diff 1)^[j] (coefC u) i = 2 * cf (shiftedField (realField u) j) (i+1) := by
  have e : coefC u = fun i : ℕ => 2*cf (realField u) (i+1) := funext (coef_cf d.even)
  simp only [e,iter_scale,diff_cf d.complex.continuous]

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.CompactFamily.next
#print axioms MigrationGeometry.Carrier.EvenHeat.CompactFamily.direct
#print axioms MigrationGeometry.Carrier.EvenHeat.CompactFamily.decay
#print axioms MigrationGeometry.Carrier.EvenHeat.CompactFamily.scaled_coeff
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.diff_coeff
#print axioms MigrationGeometry.Carrier.EvenHeat.adjacent
