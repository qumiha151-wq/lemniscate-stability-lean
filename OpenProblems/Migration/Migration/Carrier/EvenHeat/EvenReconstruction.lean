import Migration.Carrier.EvenHeat.HalfPeriodExpansion
import Mathlib.Analysis.PSeries

/-! # All frequency moments and pointwise recovery for smooth even periodic data -/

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

theorem span_pos : -(π/2)<π/2 := by linarith [pi_pos]

theorem interval_coeff (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn span_pos f n = cf f n := by
  rw [fourierCoeffOn_eq_integral,Complex.real_smul,cf]
  simp only [fourier_coe_apply,smul_eq_mul,show π/2 - -(π/2)=π by ring,one_div,
    Complex.ofReal_inv]
  have h (q : ℝ) :
      Complex.exp (2 * ↑π * Complex.I * ↑(-n) * ↑q / ↑π) = wave (-n) q := by
    unfold wave phase
    have p : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    congr 1
    field_simp
  simp only [h]

theorem d_period (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π) :
    Function.Periodic (deriv f) π := by
  intro x
  have b := ((contDiff_infty_iff_deriv.mp d).1 (x+π)).hasDerivAt.comp_add_const x π
  rw [show (fun t => f (t+π)) = f from funext p] at b
  exact b.deriv.symm

theorem iterated (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j f) ∧ Function.Periodic (iteratedDeriv j f) π := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using And.intro d p
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2,d_period ih.1 ih.2⟩

theorem d_coeff (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π) (h : n≠0) :
    cf (deriv f) n = ((2:ℂ)*n*Complex.I)*cf f n := by
  obtain ⟨e,c⟩ := contDiff_infty_iff_deriv.mp d
  have b := fourierCoeffOn_of_hasDerivAt span_pos h
    (fun x _ => (e x).hasDerivAt) (c.continuous.intervalIntegrable _ _)
  have a : f (π/2) = f (-(π/2)) := by
    simpa only [show -(π/2)+π=π/2 by ring] using p (-(π/2))
  rw [interval_coeff,interval_coeff,a,sub_self,mul_zero,zero_sub,
    ←Complex.ofReal_sub,show π/2 - -(π/2)=π by ring] at b
  have v : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have w : (n:ℂ) ≠ 0 := by exact_mod_cast h
  rw [b]
  field_simp

theorem jet_norm (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π) (h : n≠0) (j : ℕ) :
    ‖cf (iteratedDeriv j f) n‖ = (2*|(n:ℝ)|)^j * ‖cf f n‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨u,v⟩ := iterated d p j
    rw [iteratedDeriv_succ,d_coeff u v h,norm_mul,norm_mul,norm_mul,Complex.norm_I,
      mul_one,show ‖(2:ℂ)‖=2 by norm_num,←Complex.ofReal_intCast,Complex.norm_real,
      Real.norm_eq_abs,ih,pow_succ']
    ring

end

/-! ## Summability of every frequency moment from smoothness alone -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}

theorem cf_bound (b : ∀ q∈Icc (-(π/2)) (π/2), ‖f q‖≤A) (n : ℤ) : ‖cf f n‖≤A := by
  have a := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=-(π/2)) (b:=π/2) (C:=A) (f:=fun q => wave (-n) q*f q) (by
      rw [uIoc_of_le span_pos.le]
      intro x h
      rw [norm_mul,wave_norm,one_mul]
      exact b x (Ioc_subset_Icc_self h))
  rw [cf,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    inv_mul_le_iff₀ pi_pos,mul_comm]
  rwa [show π/2 - -(π/2)=π by ring,abs_of_pos pi_pos] at a

theorem mode_norm (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π) (i j : ℕ) :
    ‖cf (iteratedDeriv j f) (i+1)‖ = harmonic i ^ j * ‖cf f (i+1)‖ := by
  rw [jet_norm d p (by omega),harmonic_eq,Int.cast_add,Int.cast_one,Int.cast_natCast,
    abs_of_pos (by positivity)]

theorem jet_max (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π) (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ i : ℕ, harmonic i ^ j * ‖cf f (i+1)‖ ≤ C := by
  obtain ⟨A,h⟩ := (isCompact_Icc (a:=-(π/2)) (b:=π/2)).exists_bound_of_continuousOn
    (iterated d p j).1.continuous.continuousOn
  refine ⟨A,(norm_nonneg _).trans (h _ (left_mem_Icc.mpr span_pos.le)),fun i => ?_⟩
  rw [←mode_norm d p]
  exact cf_bound h _

theorem harmonic_series : Summable (fun i => 1 / harmonic i ^ 2) := by
  have v := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (by norm_num : 1<(2:ℕ)))
  refine v.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
  rw [harmonic_eq,Nat.cast_succ]
  gcongr
  linarith

theorem moments (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π) (j : ℕ) :
    Summable (fun i : ℕ => harmonic i ^ j * ‖cf f (i+1)‖) := by
  obtain ⟨C,_,v⟩ := jet_max d p (j+2)
  apply (harmonic_series.mul_left C).of_nonneg_of_le
  · intro i; have := harmonic_pos i; positivity
  intro i
  have := harmonic_pos i
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_trans _ (v i)
  rw [pow_add]; exact le_of_eq (by ring)

theorem cf_summable (d : ContDiff ℝ ∞ f) (p : Function.Periodic f π)
    (s : ∀ q, f (-q)=f q) : Summable (cf f) := by
  have u : Summable (fun i : ℕ => cf f i) := by
    rw [←summable_nat_add_iff 1]
    apply Summable.of_norm
    simpa only [pow_zero,one_mul,Nat.cast_add,Nat.cast_one] using moments d p 0
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨u,by simpa only [cf_neg s] using u⟩

end

/-! ## Exact reconstruction and quantitative coefficient bounds for all smooth even data -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}

structure Regular (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  periodic : Function.Periodic u π
  even : ∀ q, u (-q) = u q

namespace Regular

theorem complex (a : Regular u) : ContDiff ℝ ∞ (realField u) :=
  Complex.ofRealCLM.contDiff.comp a.smooth

theorem symmetric (a : Regular u) (q : ℝ) : realField u (-q) = realField u q :=
  congrArg Complex.ofReal (a.even q)

theorem recovery (a : Regular u) (q : ℝ) :
    HasSum (fun i => coef u i * cos (harmonic i*q)) (u q - mean u) :=
  cosine_sum a.smooth.continuous a.periodic a.even
    (cf_summable a.complex (of_real_period a.periodic) a.symmetric) q

theorem abs_coef (a : Regular u) (i : ℕ) :
    |coef u i| = 2 * ‖cf (realField u) (i+1)‖ := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,coef_cf a.even,norm_mul]
  norm_num

theorem rapid (a : Regular u) (j : ℕ) : Summable (fun i => harmonic i^j * |coef u i|) := by
  have h := (moments a.complex (of_real_period a.periodic) j).mul_left 2
  simpa only [a.abs_coef,mul_left_comm (2:ℝ)] using h

theorem real_jet (b : ContDiff ℝ ∞ u) (j : ℕ) :
    iteratedDeriv j (realField u) = realField (iteratedDeriv j u) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have d : deriv (realField u) = realField (deriv u) := funext fun x =>
      ((contDiff_infty_iff_deriv.mp b).1 x).hasDerivAt.ofReal_comp.deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ' (f:=u),d,ih (contDiff_infty_iff_deriv.mp b).2]

theorem bound (a : Regular u) (b : ∀ q∈Icc (-(π/2)) (π/2), |iteratedDeriv j u q| ≤ A)
    (i : ℕ) : harmonic i^j * |coef u i| ≤ 2*A := by
  rw [a.abs_coef,mul_left_comm,←mode_norm a.complex (of_real_period a.periodic),
    real_jet a.smooth]
  apply mul_le_mul_of_nonneg_left (cf_bound ?_ _) (by norm_num : (0:ℝ)≤2)
  intro q w
  rw [realField,Complex.norm_real,Real.norm_eq_abs]
  exact b q w

end Regular

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.jet_norm
#print axioms MigrationGeometry.Carrier.EvenHeat.d_coeff
#print axioms MigrationGeometry.Carrier.EvenHeat.moments
#print axioms MigrationGeometry.Carrier.EvenHeat.cf_summable
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.recovery
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.rapid
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.bound
