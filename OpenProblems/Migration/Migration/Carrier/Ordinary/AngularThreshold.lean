import Migration.Carrier.Ordinary.AngularPrimitive

/-! # Uniform second-energy control by fourth-order dissipation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


private theorem point_forcing {v w p B Y : ℝ} (hv : v^4 ≤ 4*B*(1+Y))
    (hp : |p| ≤ 8*B^2*(1+Y)) :
    (-(5/2)*v^2*w + v*p)^2 ≤ 50*B*(1+Y)*w^2 + (128*B^4*(1+Y)^2)*v^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hs
  have a := mul_le_mul_of_nonneg_right hv (sq_nonneg w)
  have b := mul_le_mul_of_nonneg_right hs (sq_nonneg v)
  nlinarith only [a,b,sq_nonneg (-(5/2)*v^2*w - v*p)]

private theorem total_forcing {B Y K : ℝ} (hb : 1 ≤ B) (hy : 0 ≤ Y) (hk : K ≤ B) :
    50*B*(1+Y)*Y + 128*B^4*(1+Y)^2*K ≤ 256*B^5*(1+Y)^2 := by
  have b : 0 ≤ B := zero_le_one.trans hb
  have bb : B ≤ B^5 := le_self_pow₀ hb (by decide)
  have yy : Y ≤ 1+Y := by linarith
  calc
    _ ≤ 50*B^5*(1+Y)*(1+Y) + 128*B^4*(1+Y)^2*B := by gcongr
    _ = 178*B^5*(1+Y)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- For a phase with controlled first derivative the nonlinear
term has at most quadratic growth in the second-derivative energy. -/
theorem nonlinear_energy {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    {B : ℝ} (hb : 1 ≤ B) (he : jetEn 1 f ≤ B)
    (ss : ∀ x ∈ Icc 0 period, (iteratedDeriv 1 f x)^2 ≤ B + jetEn 2 f)
    (ff : ∀ x ∈ Icc 0 period, (iteratedDeriv 1 f x)^4 ≤ 4*B*(1+jetEn 2 f)) :
    (∫ x in (0:ℝ)..period, (phaseNonlin f x)^2) ≤ 256 * B^5 * (1 + jetEn 2 f)^2 := by
  let Y := jetEn 2 f
  let a := 50*B*(1+Y)
  let b := 128*B^4*(1+Y)^2
  have hy : 0 ≤ Y := jetEn_nonneg 2 f
  have u : Continuous (fun x => a*(iteratedDeriv 2 f x)^2) :=
    continuous_const.mul ((smooth_jet sm 2).pow 2)
  have v : Continuous (fun x => b*(iteratedDeriv 1 f x)^2) :=
    continuous_const.mul ((smooth_jet sm 1).pow 2)
  have point (x : ℝ) (hx : x ∈ Icc 0 period) :
      (phaseNonlin f x)^2 ≤ a*(iteratedDeriv 2 f x)^2 + b*(iteratedDeriv 1 f x)^2 := by
    exact point_forcing (ff x hx) (centered_stress_bound sm hb he ss x hx)
  have r := intervalIntegral.integral_mono_on (μ:=volume) PhysicalModes.period_pos.le
    (((phaseNonlin_cont sm).pow 2).intervalIntegrable ..) ((u.add v).intervalIntegrable ..) point
  simp only [Pi.add_apply] at r
  rw [intervalIntegral.integral_add (u.intervalIntegrable ..) (v.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at r
  exact r.trans (total_forcing hb hy he)

theorem wound_forcing (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period)
    (hb : 1 ≤ B) (he : allowance m f ≤ B) :
    (∫ x in (0:ℝ)..period, (phaseNonlin (angle m f) x)^2) ≤ 256 * B^5 * (1 + jetEn 2 f)^2 := by
  have e : jetEn 2 (angle m f) = jetEn 2 f := higher_energy m c 0
  rw [← e]
  exact nonlinear_energy (smooth_angle m c) hb ((full_le m f).trans he)
    (fun _ hx => point_sq c p he hx) (fun _ hx => point_four c p he hx)

end

/-! ## Fourth-order dissipation bounds the second energy -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


/-- Once the first derivative is controlled there is a uniform threshold
for the second energy, independent of native duration and all higher jets. -/
theorem Pathway.second_bound {h : ℝ} {θ : ℝ → ℝ → ℝ} (p : Pathway h m θ)
    {B : ℝ} (hb : 1≤B) (he : ∀ t ∈ Icc 0 h, allowance m (θ t) ≤ B)
    {t : ℝ} (ht : t∈Icc 0 h) :
    jetEn 2 (θ t) ≤ max (jetEn 2 (θ 0)) (1024*B^7) := by
  apply control_above ht.1 (p.en_cont 2) (le_max_left ..)
  intro x hx large
  have ix : x ∈ Ioo 0 h := ⟨hx.1,hx.2.trans_le ht.2⟩
  have first := he x (Ioo_subset_Icc_self ix)
  have low := coercive_fourth (p.smooth x) (p.periodic x)
    ((rest_le m (p.smooth x) (p.periodic x)).trans ((full_le _ _).trans first))
  have bound := fourth_dominates hb ((le_max_right _ _).trans large.le) low
  have en := wound_forcing (p.smooth x) (p.periodic x) hb first
  have a := second_energy_rate_bound (smooth_angle m (p.smooth x))
  have e : jetEn 4 (angle m (θ x)) = jetEn 4 (θ x) := higher_energy m (p.smooth x) 2
  rw [e,angle_d4 m ((p.smooth x).differentiable (by simp))] at a
  exact ⟨_,a.trans (sub_nonpos.mpr (en.trans bound)),p.second_rate ix⟩

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.wound_forcing
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.second_bound
