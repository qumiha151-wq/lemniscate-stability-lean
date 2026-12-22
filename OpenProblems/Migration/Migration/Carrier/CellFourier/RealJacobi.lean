import Migration.Carrier.CellFourier.RealHorizontal

/-! # Physical evaluation of the variable-speed Jacobi law on arbitrary continuous coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k₀ : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open TwoModes
variable {m l i : ℤ}

theorem jacVd_smooth : SmoothCell jacVd := by
  constructor
  · intro x
    simp only [jacVd,k_period x,p_period x]
  · exact Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun x => (5:ℝ)*k x*Carrier.p x) from
        (contDiff_const.mul k_smooth).mul p_smooth)

def delta (l : ℤ) : ℂ := if l = 0 then 1 else 0

theorem jacobi_row (n : 0 < N) (m l : ℤ) :
    row (waveNo N (LongPeriod.index N 0 m l)) l =
      symbolN N m ^ 4 * delta l + cf 0 jacU l +
        symbolN N m ^ 2 * cf 0 jacV l + symbolN N m * cf 0 jacVd l := by
  rw [row_explicit,physical_index n,show waveNo N 0 = 0 by simp [waveNo],zero_add,
    cf_deriv (cyclic_zero.mpr jacV_smooth.cyc) jacV_deriv jacVd_cont]
  simp only [symbolN,symbol,add_zero,Complex.ofReal_add,Complex.ofReal_intCast,
    Complex.ofReal_pow,mul_pow,Complex.I_sq,Complex.I_pow_four,delta]
  by_cases h : l = 0
  · simp [h]
    ring
  rw [if_neg h,if_neg h]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem carrier_tone (n : 0 < N) (m l : ℤ) (x : ℝ) :
    tone (waveNo N (LongPeriod.index N 0 m l)) x =
    tone (waveNo N m) x * Frequency.mode 0 l x := by
  rw [physical_index n,show waveNo N 0 = 0 by simp [waveNo],zero_add,add_comm,tone_add]
  simp only [Frequency.mode,add_zero]

end

/-! ## Absolute products of physical and cell modes -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k₀ : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open TwoModes
variable {m l i : ℤ}

def productTerm (N : ℤ) (p : ℤ → Paths a b) (u : ℤ → ℂ)
    (τ : Icc a b) (x : ℝ) (i : ℤ × ℤ) :=
  (p i.1 τ * tone (waveNo N i.1) x) * (u i.2 * Frequency.mode 0 i.2 x)

theorem product_sum (t : OrderSum (weight N) j p)
    {u : ℤ → ℂ} {w : ℂ} (s : Summable fun l => ‖u l‖)
    (h : HasSum (fun l => u l * Frequency.mode 0 l x) w) :
    HasSum (productTerm N p u τ x) (value N p τ x * w) := by
  apply (value_sum τ x t).mul h
  apply Summable.of_norm_bounded ((absolute_terms t τ x).mul_of_nonneg s
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  intro i
  rw [norm_mul,norm_mul (u _),mode_norm,mul_one]

theorem cell_product_sum (t : OrderSum (weight N) j p) {f : ℝ → ℂ} (h : SmoothCell f) :
    HasSum (productTerm N p (cf 0 f) τ x) (value N p τ x * f x) :=
  product_sum τ x t (smooth_fast h.cyc h.smooth).summable_norm (smooth_sum h x)

theorem unit_product_sum (t : OrderSum (weight N) j p) :
    HasSum (productTerm N p delta τ x) (value N p τ x) := by
  have r : Summable fun l => ‖delta l‖ := by
    simpa [delta,apply_ite norm] using (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  have v : HasSum (fun l => delta l * Frequency.mode 0 l x) 1 := by
    apply (hasSum_ite_eq (0:ℤ) (1:ℂ)).congr_fun
    intro l
    by_cases h : l = 0 <;> simp [delta,h,Frequency.mode,tone_zero]
  simpa only [mul_one] using product_sum τ x t r v

end

/-! ## Recovery of the physical Jacobi operator on all frequencies -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k₀ : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open TwoModes
variable {m l i : ℤ}

def jacValue (N : ℤ) (p : ℤ → Paths a b) (τ : Icc a b) (x : ℝ) :=
  value N (scalarTerm N 4 p) τ x + value N p τ x * jacU x +
    value N (scalarTerm N 2 p) τ x * jacV x + value N (scalarTerm N 1 p) τ x * jacVd x

theorem jacobi_sum (n : 0 < N) (s : OrderSum (weight N) (j+4) p) :
    HasSum (fun u : ℤ × ℤ =>
      (row (waveNo N (LongPeriod.index N 0 u.1 u.2)) u.2 * p u.1 τ) *
        tone (waveNo N (LongPeriod.index N 0 u.1 u.2)) x)
      (jacValue N p τ x) := by
  have b r (v : r ≤ 4) := (scalar_bound v s).1
  have a := unit_product_sum τ x (b 4 le_rfl)
  have c := cell_product_sum τ x s jacU_smooth
  have d := cell_product_sum τ x (b 2 (by decide)) jacV_smooth
  have e := cell_product_sum τ x (b 1 (by decide)) jacVd_smooth
  apply (((a.add c).add d).add e).congr_fun
  rintro ⟨m,l⟩
  simp only [jacobi_row n,carrier_tone n,productTerm,scalarTerm,ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

theorem jacobi_value (n : 0 < N) (s : OrderSum (weight N) (j+4) p) :
    value N (physical N p) τ x = jacValue N p τ x := by
  apply HasSum.tsum_eq
  apply ((reindex N 0).symm.hasSum_iff.mpr (jacobi_sum τ x n s)).prod_fiberwise
  intro q
  have r := (ContinuousMap.evalCLM ℂ τ).hasSum ((physical_bound n s).1 q)
  apply (r.mul_right _).congr_fun
  intro l
  change row (waveNo N (LongPeriod.index N 0 (slow N 0 q l) l)) l * p (slow N 0 q l) τ *
      tone (waveNo N (LongPeriod.index N 0 (slow N 0 q l) l)) x =
    (row (waveNo N q) l • p (q-N*l)) τ * _
  rw [index_slow,slow,sub_zero,ContinuousMap.smul_apply,smul_eq_mul]

end

/-! ## Recovery of the speed coefficient without a loss in the large-period parameter -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k₀ : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open TwoModes
variable {m l i : ℤ}

open PhaseLinear
variable {A B d σ L : ℝ} {c : ℝ × ℝ → ℝ} {H : Tangent}
  (r : Rate c A B d) (w : Clock A B a b σ)

theorem rate_value (N : ℤ) :
    value N (r.multiplier w) τ x = (c (σ*τ,(N:ℝ)⁻¹*x) : ℂ) := by
  have h : SmoothCell (fun y => (c (σ*τ,y):ℂ)) :=
    ⟨fun y => by rw [r.period],Complex.ofRealCLM.contDiff.comp
      (r.smooth.comp (contDiff_const.prodMk contDiff_id))⟩
  apply HasSum.tsum_eq
  apply (smooth_sum h ((N:ℝ)⁻¹*x)).congr_fun
  intro m
  rw [tone_scaled]
  rfl

theorem vertical_value (n : 0 < N) (s : Assembly.Vertical N (supScale a b) j p q L) :
    value N (lhs r w (supTimes a b) N p q) τ x =
      value N q τ x + c (σ*τ,(N:ℝ)⁻¹*x) * jacValue N p τ x := by
  have v : OrderSum (weight N) (j+4) p := s.space
  have z := (physical_bound n v).2.1
  have m : OrderSum wt j (r.multiplier w) := (r.multiplier_norm w j).sum
  have l := (slow_norm n m).1
  change value N (q + times (supTimes a b) (r.multiplier w) (physical N p)) τ x = _
  rw [value_add τ x s.time (times_bound (supTimes a b) l z).2.1,value_times τ x l z,
    rate_value,jacobi_value τ x n v]

def realJet (N : ℤ) (k : ℕ) (p : ℤ → Paths a b) (τ : Icc a b) (x : ℝ) :=
  (value N (scalarTerm N k p) τ x).re

def jetV (N : ℤ) (p q : ℤ → Paths a b) (τ : Icc a b) (x : ℝ) : Modulation.Vertical.RealJet :=
  (realJet N 0 p τ x,realJet N 1 p τ x,realJet N 2 p τ x,realJet N 3 p τ x,
    realJet N 4 p τ x,(value N q τ x).re)

def jacReal (x : ℝ) (v : Modulation.Vertical.RealJet) :=
  v.2.2.2.2.1 + 5/2 * (Carrier.k x ^ 2 * v.2.2.1 + 2*Carrier.k x*Carrier.p x*v.2.1) +
    (3*Carrier.p x ^ 2-Carrier.k x ^ 4/2)*v.1

theorem scalar_zero (N : ℤ) (p : ℤ → Paths a b) : scalarTerm N 0 p = p :=
  funext fun _ => by rw [scalarTerm,pow_zero,one_smul]

theorem jac_real (N : ℤ) (p q : ℤ → Paths a b) :
    (jacValue N p τ x).re = jacReal x (jetV N p q τ x) := by
  simp only [jacValue,jacReal,jetV,realJet,scalar_zero,jacU,jacV,jacVd,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem vertical_real {Y : ℝ → ℝ → ℂ} (g₀ : Dilation A B a b (TwoModes.rate N))
    (r : Rate H.c A B d) (n : 0 < N) (h : H.Fits Y A B)
    (s : Assembly.Vertical N (supScale a b) j p q L) :
    (value N (lhs r g₀.clock (supTimes a b) N p q) τ x).re =
      (value N q τ x).re + Modulation.speedPower Y (point N τ x) * jacReal x (jetV N p q τ x) := by
  rw [vertical_value τ x r g₀.clock n s,Complex.add_re,Complex.re_ofReal_mul,jac_real τ x N p q]
  have e := congrFun (h _ (g₀.clock.range _ τ.property)) ((N:ℝ)⁻¹*x)
  unfold Tangent.c
  rw [show H.Z.fn (TwoModes.rate N * τ,(N:ℝ)⁻¹*x) = _ from e]
  rfl

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.jacobi_row
#print axioms MigrationGeometry.Carrier.CellFourier.unit_product_sum
#print axioms MigrationGeometry.Carrier.CellFourier.jacobi_value
#print axioms MigrationGeometry.Carrier.CellFourier.vertical_value
#print axioms MigrationGeometry.Carrier.CellFourier.vertical_real
