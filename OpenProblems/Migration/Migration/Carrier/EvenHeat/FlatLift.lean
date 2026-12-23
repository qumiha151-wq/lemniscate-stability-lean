import Migration.Carrier.EvenHeat.LocalizedCoefficient

/-! # Smoothness, compact rescaling and uniform Fourier estimates for the exact flat lift -/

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
variable {Z : ℝ} {P : ℕ}
namespace Lift
variable {W H κ : ℝ}

def χ (x : ℝ) := Real.smoothTransition (3-x)
def argument (ρ q : ℝ) := (1-|cos q|)/ρ^2
def height (ρ Z q : ℝ) := Z * χ (argument ρ q)

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem plateau (h : x≤2) : χ x=1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1≤3-x)

theorem stop (h : 3≤x) : χ x=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith : 3-x≤0)

theorem nonneg (z : 0≤Z) (ρ q : ℝ) : 0 ≤ height ρ Z q :=
  mul_nonneg z (Real.smoothTransition.nonneg _)

theorem upper (z : 0≤Z) (ρ q : ℝ) : height ρ Z q ≤ Z :=
  mul_le_of_le_one_right z (Real.smoothTransition.le_one _)

theorem top (ρ Z : ℝ) : height ρ Z 0 = Z := by
  rw [height,plateau,mul_one]
  norm_num [argument]

theorem smooth (r : 0<ρ) (v : ρ≤1/8) (Z : ℝ) : ContDiff ℝ ∞ (height ρ Z) := by
  have s := χ_smooth
  apply contDiff_iff_contDiffAt.mpr
  intro q
  rcases lt_trichotomy (cos q) 0 with h|h|h
  · have c : ContDiff ℝ ∞ (fun y => Z * χ ((1- -cos y)/ρ^2)) := by fun_prop
    apply c.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_cos.tendsto q).eventually (gt_mem_nhds h)] with y hy
    rw [height,argument,abs_of_neg (show cos y<0 from hy)]
  · have c : Continuous (argument ρ) := by unfold argument; fun_prop
    have z : 3<argument ρ q := by
      rw [argument,h,abs_zero,lt_div_iff₀ (by positivity)]
      nlinarith
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(c.tendsto q).eventually (lt_mem_nhds z)] with y hy
    rw [height,stop (show 3≤argument ρ y from le_of_lt hy),mul_zero]
  have c : ContDiff ℝ ∞ (fun y => Z * χ ((1-cos y)/ρ^2)) := by fun_prop
  apply c.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_cos.tendsto q).eventually (lt_mem_nhds h)] with y hy
  rw [height,argument,abs_of_pos (show 0<cos y from hy)]

theorem regular (r : 0<ρ) (v : ρ≤1/8) (Z : ℝ) : Regular (height ρ Z) :=
  ⟨smooth r v Z,fun q => by simp [height,argument,cos_add_pi],
    fun q => by simp [height,argument]⟩

end Lift

end

/-! ## Remove the apparent zero-width singularity and prove exact compact rescaling -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}
variable {Z : ℝ} {P : ℕ}
namespace Lift
variable {W H κ : ℝ}

def scaled (p : ℝ × ℝ) := 2 * (cardinal (p.1*p.2/2) * (p.2/2))^2

def bump (p : ℝ × ℝ) : ℂ :=
  ↑(χ (scaled p) * SlowHeat.cutoff ((p.2/(2*π))^2))

theorem half_angle (q : ℝ) : 1-cos q = 2*sin (q/2)^2 := by
  have u := cos_two_mul' (q/2)
  rw [show 2*(q/2)=q by ring] at u
  linarith only [u,sin_sq_add_cos_sq (q/2)]

theorem scaled_eq (r : 0<ρ) (b : q∈Set.Icc (-(π/2)) (π/2)) :
    argument ρ q = scaled (ρ,q/ρ) := by
  rw [argument,abs_of_nonneg (cos_nonneg_of_mem_Icc b),half_angle,scaled,
    mul_div_cancel₀ _ r.ne',←cardinal_sin (q/2)]
  ring

theorem far (r : 0<ρ) (b : q∈Set.Icc (-(π/2)) (π/2))
    (z : 2*π < |q/ρ|) : χ (argument ρ q) = 0 := by
  have y : |q|≤π/2 := abs_le.mpr b
  rw [abs_div,abs_of_pos r,lt_div_iff₀ r] at z
  have h : 2*ρ ≤ 2/π * (|q|/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    linarith
  have d := h.trans (mul_le_sin (by positivity) (by linarith [pi_pos]))
  have e : sin (|q|/2)^2 = sin (q/2)^2 := by
    rcases le_total 0 q with a|a
    · rw [abs_of_nonneg a]
    rw [abs_of_nonpos a,neg_div,sin_neg,neg_sq]
  apply stop
  rw [argument,abs_of_nonneg (cos_nonneg_of_mem_Icc b),half_angle,←e,le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity : 0≤2*ρ) d 2]

theorem compact : CompactFamily (4*π) bump := by
  have u := χ_smooth
  have v := cardinal_smooth
  have w := SlowHeat.cutoff_smooth
  refine ⟨by positivity,?_,fun ρ x h => ?_⟩
  · have o : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    unfold bump scaled
    fun_prop
  have b : 2 ≤ (x/(2*π))^2 := by
    have e : 2 ≤ |x/(2*π)| := by
      rw [abs_div,abs_of_pos (by positivity : 0<2*π),le_div_iff₀ (by positivity)]
      linarith
    nlinarith [sq_abs (x/(2*π))]
  simp only [bump,SlowHeat.cutoff_stop b,mul_zero,Complex.ofReal_zero]

theorem rescaled (r : 0<ρ) (Z : ℝ) : Rescaled bump ρ Z (height ρ Z) := by
  intro q b
  rw [realField,height,slice,bump,←scaled_eq r b]
  rcases le_or_gt |q/ρ| (2*π) with l|l
  · have c : |q/ρ/(2*π)| ≤ 1 := by
      rw [abs_div,abs_of_pos (by positivity : 0<2*π),div_le_one (by positivity)]
      exact l
    have w : (q/ρ/(2*π))^2 ≤ 1 := by nlinarith [sq_abs (q/ρ/(2*π)),abs_nonneg (q/ρ/(2*π))]
    rw [SlowHeat.cutoff_unit w,mul_one,Complex.ofReal_mul]
  simp only [far r b l,zero_mul,mul_zero,Complex.ofReal_zero]

end Lift

end

/-! ## Global and off-turn Fourier estimates for the original flat-topped lift -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}
variable {Z : ℝ} {P : ℕ}
namespace Lift
variable {W H κ : ℝ}
open HeatFourier

theorem room (r : 0<ρ) (b : ρ≤1/8) : ρ∈Set.Ioc (0:ℝ) 1 ∧ ρ*(4*π)≤π/2 :=
  ⟨⟨r,by linarith⟩,by nlinarith [pi_pos]⟩

theorem mean_size : ∃ C : ℝ, 0<C ∧ ∀ ρ : ℝ, 0<ρ → ρ≤1/8 → ∀ Z : ℝ,
    |mean (height ρ Z)| ≤ C*|Z| * ρ := by
  obtain ⟨C,p,h⟩ := compact.mean_bound
  exact ⟨C,p,fun ρ r b Z => h ρ (room r b).1 (room r b).2 Z _ (rescaled r Z)⟩

theorem differences (m P : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ ρ : ℝ, 0<ρ → ρ≤1/8 → ∀ Z : ℝ,
    DifferenceDecay (height ρ Z) ρ (C*|Z|) m P := by
  obtain ⟨C,p,h⟩ := compact.coefficients m P
  exact ⟨C,p,fun ρ r b Z => h ρ (room r b).1 (room r b).2 Z _ (regular r b Z) (rescaled r Z)⟩

def amount (k : ℕ) := (differences 4 (2*k+4)).choose

theorem amount_pos (k : ℕ) : 0<amount k := (differences 4 (2*k+4)).choose_spec.1

theorem fields (r : 0<ρ) (b : ρ≤1/8) (n : 2≤N) (s : 1≤ρ*N) (h : 1≤k)
    {J : ℕ} (w : k≤J) (a : α∈Set.Icc (0:ℝ) (1/2)) (Z : ℝ) :
    Global (height ρ Z) k J α N ρ (fee J * (amount k*|Z|)) ∧
    ∀ (G : ℝ → ℝ) (B : ℝ), Continuous G → 0≤B → Off.Away G B 4 →
      Off.Local (height ρ Z) J k α N (amount k*|Z| * ρ * B) G := by
  have d := (differences 4 (2*k+4)).choose_spec.2 ρ r b Z
  exact ⟨d.zero.global r n s w h a,fun _ _ c z y =>
    Off.local_all (regular r b Z) d r n s w a h c z y⟩

end Lift

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.regular
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.top
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.compact
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.rescaled
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.fields
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.mean_size
