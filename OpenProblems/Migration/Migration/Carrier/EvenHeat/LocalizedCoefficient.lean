import Migration.Carrier.EvenHeat.RescaledTransform
import Migration.Carrier.Evolution.SmoothIntegral

/-! # All coefficient differences and the mean of a rescaled smooth compact profile -/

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
open Evolution

/-- An integral version of sinc, smooth also at the origin. -/
def cardinal := unitAvg (fun x : ℝ × ℝ => cos (x.1*x.2))

theorem cardinal_smooth : ContDiff ℝ ∞ cardinal := unitAvg_smooth (by fun_prop)

theorem cardinal_sin (q : ℝ) : cardinal q * q = sin q := by
  have v : (∫ t in (0:ℝ)..1, cos (q*t)*q) = sin (q*1)-sin (q*0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => sin (q*t))
    · intro t _
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul q).sin
    · exact (show Continuous (fun t => cos (q*t)*q) from by fun_prop).intervalIntegrable _ _
  rw [cardinal,unitAvg_interval,←intervalIntegral.integral_mul_const]
  simpa using v

def factor (p : ℝ × ℝ) : ℂ :=
  -2 * Complex.I * (p.2:ℂ) * cardinal (p.1*p.2) * phase (-(p.1*p.2))

theorem factor_smooth : ContDiff ℝ ∞ factor := by
  have o : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have h := cardinal_smooth
  unfold factor phase
  fun_prop

theorem gap_sin (q : ℝ) : gap q = -2 * Complex.I * sin q * phase (-q) := by
  have e : gap q = (phase (-q)-phase q)*phase (-q) := by
    rw [gap,wave,sub_mul,phase,phase,phase,←Complex.exp_add,←Complex.exp_add]
    push_cast
    ring_nf
    simp
    ring
  rw [e]
  congr 1
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_sin]
  ring

theorem factor_eq (r : 0<ρ) (q : ℝ) : gap q = (ρ:ℂ) * factor (ρ,q/ρ) := by
  rw [gap_sin,←cardinal_sin q,factor,mul_div_cancel₀ q r.ne']
  push_cast
  have z : (ρ:ℂ) ≠ 0 := by exact_mod_cast r.ne'
  field_simp

def moment (F : ℝ × ℝ → ℂ) (j : ℕ) (p : ℝ × ℝ) := factor p ^ j * F p

theorem CompactFamily.moment_family (h : CompactFamily R F) (j : ℕ) :
    CompactFamily R (moment F j) :=
  ⟨h.pos,(factor_smooth.pow j).mul h.smooth,fun ρ x p => by
    rw [moment,h.outside _ _ p,mul_zero]⟩

end

/-! ## Uniform decay of the coefficient differences for every rescaled compact bump -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}
variable {Z : ℝ} {P : ℕ}

/-- Representation is required only on one fundamental interval. -/
def Rescaled (F : ℝ × ℝ → ℂ) (ρ Z : ℝ) (u : ℝ → ℝ) :=
  ∀ q∈Set.Icc (-(π/2)) (π/2), realField u q = (Z:ℂ) * slice F ρ (q/ρ)

theorem Rescaled.insert (d : Rescaled F ρ Z u) (r : 0<ρ) (j : ℕ) (q : ℝ)
    (v : q∈Set.Icc (-(π/2)) (π/2)) :
    shiftedField (realField u) j q = (ρ^j * (Z:ℂ)) * slice (moment F j) ρ (q/ρ) := by
  rw [shiftedField,d q v,factor_eq r]
  simp only [slice,moment,mul_pow]
  ring

theorem Rescaled.exact (d : Rescaled F ρ Z u) (s : Regular u)
    (h : CompactFamily R F) (r : 0<ρ) (b : ρ*R ≤ π/2) (j i : ℕ) :
    (SpatialDifference.diff 1)^[j] (coefC u) i =
      (2:ℂ) * (π:ℂ)⁻¹ * (Z:ℂ) * (ρ:ℂ)^(j+1) *
        transform (slice (moment F j) ρ) (ρ*harmonic i) := by
  rw [s.diff_coeff,(h.moment_family j).scaled_coeff r b (d.insert r j),
    Int.cast_add,Int.cast_natCast,Int.cast_one,harmonic_eq,pow_succ]
  ring

theorem CompactFamily.one_order (h : CompactFamily R F) (j P : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ ρ∈Set.Ioc (0:ℝ) 1, ρ*R≤π/2 → ∀ (Z : ℝ) (u : ℝ → ℝ),
      Regular u → Rescaled F ρ Z u → ∀ i,
        mesh ρ i^(P+j) * ‖(diff 1)^[j] (coefC u) i‖ ≤ C*|Z| * ρ^(j+1) := by
  obtain ⟨D,p,v⟩ := (h.moment_family j).decay (P+j)
  refine ⟨2*π⁻¹*D,by positivity,fun ρ r b Z u s d i => ?_⟩
  have q := r.1
  have z := harmonic_pos i
  have y := v ρ ⟨q.le,r.2⟩ (ρ*harmonic i)
  rw [abs_of_pos (mul_pos q z)] at y
  rw [d.exact s h q b]
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    abs_of_pos q,show ‖(2:ℂ)‖=2 by norm_num]
  unfold mesh
  have g := mul_le_mul_of_nonneg_left y
    (show 0 ≤ 2*π⁻¹*|Z| * ρ^(j+1) from by positivity)
  linarith only [g]

theorem CompactFamily.coefficients (h : CompactFamily R F) (m P : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ ρ∈Set.Ioc (0:ℝ) 1, ρ*R≤π/2 → ∀ (Z : ℝ) (u : ℝ → ℝ),
      Regular u → Rescaled F ρ Z u → DifferenceDecay u ρ (C*|Z|) m P := by
  choose D p v using fun j => h.one_order j P
  let C := ∑ j∈Finset.range (m+1), D j
  have g (j : ℕ) (w : j≤m) : D j ≤ C := Finset.single_le_sum (f:=D) (fun i _ => (p i).le)
    (Finset.mem_range.mpr (by omega))
  refine ⟨C,(p 0).trans_le (g 0 (Nat.zero_le _)),fun ρ r b Z u s d j w i => ?_⟩
  have y := r.1
  apply (v j ρ r b Z u s d i).trans
  gcongr
  exact g j w

end

/-! ## The mean has the same support-width gain before removing the constant harmonic -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}
variable {Z : ℝ} {P : ℕ}

theorem Rescaled.mean_eq (d : Rescaled F ρ Z u) (h : CompactFamily R F) (r : 0<ρ)
    (b : ρ*R ≤ π/2) : (mean u:ℂ) =
      (π:ℂ)⁻¹ * ((Z:ℂ) * ((ρ:ℂ) * transform (slice F ρ) 0)) := by
  rw [←cf_zero,h.scaled_coeff r b d 0,Int.cast_zero,mul_zero,mul_zero]

theorem CompactFamily.mean_bound (h : CompactFamily R F) :
    ∃ C : ℝ, 0<C ∧ ∀ ρ∈Set.Ioc (0:ℝ) 1, ρ*R≤π/2 → ∀ (Z : ℝ) (u : ℝ → ℝ),
      Rescaled F ρ Z u → |mean u| ≤ C*|Z| * ρ := by
  obtain ⟨D,p,w⟩ := h.direct
  refine ⟨π⁻¹*D,by positivity,fun ρ r b Z u d => ?_⟩
  have z := r.1
  rw [←Real.norm_eq_abs,←Complex.norm_real,d.mean_eq h z b]
  simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,abs_of_pos z]
  linarith only [mul_le_mul_of_nonneg_left (w ρ ⟨z.le,r.2⟩ 0)
    (by positivity : 0≤π⁻¹*|Z| * ρ)]

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.cardinal_sin
#print axioms MigrationGeometry.Carrier.EvenHeat.factor_smooth
#print axioms MigrationGeometry.Carrier.EvenHeat.factor_eq
#print axioms MigrationGeometry.Carrier.EvenHeat.CompactFamily.coefficients
#print axioms MigrationGeometry.Carrier.EvenHeat.Rescaled.exact
#print axioms MigrationGeometry.Carrier.EvenHeat.CompactFamily.mean_bound
