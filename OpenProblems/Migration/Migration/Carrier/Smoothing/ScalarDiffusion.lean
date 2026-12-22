import Migration.Carrier.ArcGauge.EqualPassage

/-! # The semilinear arclength equation with scalar fourth order part -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ → E}

theorem speeds (d : Immersion a b X) (e : Slab a b (j+1) X) :
    Slab a b j (fun t => Flow.speed (X t)) :=
  e.partial.map (H:=norm) (fun _ h x => contDiffAt_id.norm ℝ (d.speed _ h x))

theorem arc_space (d : Immersion a b X) (e : Slab a b (j+1) X)
    (p : Slab a b (j+1) f) :
    Slab a b j (fun t => Flow.arcDerivative (X t) (f t)) := by
  have k := (speeds d e).map (H:=fun r => r⁻¹)
    (fun _ h x => contDiffAt_id.inv (norm_ne_zero_iff.mpr (d.speed _ h x)))
  exact k.smul p.partial

theorem normal_space (d : Immersion a b X) (e : Slab a b (j+1) X) :
    Slab a b j (fun t => Flow.normal (X t)) :=
  (arc_space d e e).map (H:=fun z => Complex.I * z)
    (fun _ _ _ => contDiffAt_const.mul contDiffAt_id)

theorem curvature_inner (γ : ℝ → ℂ) (x : ℝ) :
    Flow.curvature γ x =
      inner ℝ (Flow.normal γ x) (Flow.arcDerivative γ (Flow.tangent γ) x) := by
  rw [Flow.normal,normal_pair,bend_intrinsic]

theorem bend_space (d : Immersion a b X) (e : Slab a b (j+2) X) :
    Slab a b j (fun t => Flow.curvature (X t)) := by
  have k := e.lower (Nat.le_succ (j+1))
  have l := normal_space d k
  have q := arc_space d k (arc_space d e e)
  simp only [show (fun t => Flow.curvature (X t)) = fun t x =>
    inner ℝ (Flow.normal (X t) x)
      (Flow.arcDerivative (X t) (Flow.tangent (X t)) x) from
      funext fun t => funext (curvature_inner (X t))]
  exact (l.pair q).map (H:=fun p => inner ℝ p.1 p.2)
    (fun _ _ _ => contDiffAt_fst.inner ℝ contDiffAt_snd)

theorem gradient_space (d : Immersion a b X) (e : Slab a b (j+3) X) :
    Slab a b j (fun t => Flow.curvatureGradient (X t)) :=
  arc_space d (e.lower (by omega)) (bend_space d (j:=j+1) e)

variable (d : Immersion a b X) (h : t ∈ Icc a b)
include d h

theorem bend_slope (x : ℝ) :
    HasDerivAt (Flow.curvature (X t))
      (Flow.speed (X t) x * Flow.curvatureGradient (X t) x) x := by
  have k := bend_space d (j:=3) (slab_equiv.mpr d.spatial)
  apply (k.d h x).congr_deriv
  rw [Flow.curvatureGradient,Flow.arcDerivative,smul_eq_mul,mul_inv_cancel_left₀
    (show Flow.speed (X t) x ≠ 0 from norm_ne_zero_iff.mpr (d.speed _ h x))]

theorem gradient_slope (x : ℝ) :
    HasDerivAt (Flow.curvatureGradient (X t))
      (Flow.speed (X t) x * Flow.curvatureSecond (X t) x) x := by
  have k := gradient_space d (j:=2) (slab_equiv.mpr d.spatial)
  apply (k.d h x).congr_deriv
  rw [Flow.curvatureSecond,Flow.arcDerivative,smul_eq_mul,mul_inv_cancel_left₀
    (show Flow.speed (X t) x ≠ 0 from norm_ne_zero_iff.mpr (d.speed _ h x))]

end

/-! ## Fourth derivative in a frame of constant spatial speed -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}

variable (d : EqualFlow a b κ X) (h : t ∈ Icc a b)
include d h

theorem position_d (x : ℝ) :
    HasDerivAt (X t) (ArcGauge.stretch (X t) • Flow.tangent (X t) x) x := by
  have k := tangent_scale (d.speed _ h x)
  rw [d.scale _ h] at k
  exact (curve_d d.toImmersion h x).hasDerivAt.congr_deriv k

theorem tangent_d (x : ℝ) :
    HasDerivAt (Flow.tangent (X t))
      ((ArcGauge.stretch (X t) * Flow.curvature (X t) x) • Flow.normal (X t) x) x := by
  simpa only [d.scale _ h,mul_comm (ArcGauge.stretch (X t))] using
    tangent_deriv (slope_d d.toImmersion h x) (d.speed _ h x)

theorem normal_d (x : ℝ) :
    HasDerivAt (Flow.normal (X t))
      ((-(ArcGauge.stretch (X t) * Flow.curvature (X t) x)) • Flow.tangent (X t) x) x := by
  apply ((tangent_d d h x).const_mul Complex.I).congr_deriv
  rw [Flow.normal,mul_smul_comm,← mul_assoc,Complex.I_mul_I,
    neg_one_mul,smul_neg,neg_smul]

theorem bend_d (x : ℝ) :
    HasDerivAt (Flow.curvature (X t))
      (ArcGauge.stretch (X t) * Flow.curvatureGradient (X t) x) x := by
  simpa only [d.scale _ h] using bend_slope d.toImmersion h x

theorem gradient_d (x : ℝ) :
    HasDerivAt (Flow.curvatureGradient (X t))
      (ArcGauge.stretch (X t) * Flow.curvatureSecond (X t) x) x := by
  simpa only [d.scale _ h] using gradient_slope d.toImmersion h x

theorem two_x :
    iteratedDeriv 2 (X t) = ArcGauge.stretch (X t)^2 •
      (Flow.curvature (X t) • Flow.normal (X t)) := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,
    show deriv (X t) = ArcGauge.stretch (X t) • Flow.tangent (X t) from
      funext fun x => (position_d d h x).deriv]
  funext x
  rw [((tangent_d d h x).const_smul (ArcGauge.stretch (X t))).deriv]
  simp only [Pi.smul_apply, Pi.smul_apply',smul_smul,sq,mul_assoc]

theorem three_x :
    iteratedDeriv 3 (X t) = ArcGauge.stretch (X t)^3 •
      (Flow.curvatureGradient (X t) • Flow.normal (X t) -
        (Flow.curvature (X t))^2 • Flow.tangent (X t)) := by
  rw [iteratedDeriv_succ (n:=2),two_x d h]
  funext x
  rw [(((bend_d d h x).smul (normal_d d h x)).const_smul (ArcGauge.stretch (X t)^2)).deriv]
  simp only [Pi.smul_apply, Pi.smul_apply',Pi.sub_apply,Pi.pow_apply]
  module

theorem four_x :
    iteratedDeriv 4 (X t) = ArcGauge.stretch (X t)^4 •
      ((Flow.curvatureSecond (X t) - (Flow.curvature (X t))^3) • Flow.normal (X t) -
        ((3:ℝ) • (Flow.curvature (X t) * Flow.curvatureGradient (X t))) • Flow.tangent (X t)) := by
  rw [iteratedDeriv_succ (n:=3),three_x d h]
  funext x
  have u := ((gradient_d d h x).smul (normal_d d h x)).sub
    (((bend_d d h x).pow 2).smul (tangent_d d h x))
  rw [(u.const_smul (ArcGauge.stretch (X t)^3)).deriv]
  simp only [Pi.smul_apply, Pi.smul_apply',Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul]
  module

end

/-! ## Removal of the fourth derivative from the tangential primitive -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}

/-- A derivative of curvature is absorbed into the primitive before estimating it. -/
def potential (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  tangentFlux κ γ x - fluxMean κ γ + Flow.curvature γ x * Flow.curvatureGradient γ x

def cost (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  Flow.curvatureGradient γ x ^ 2 + κ * Flow.curvature γ x ^ 2 - Flow.curvature γ x ^ 4 / 2

theorem potential_periodic (d : Immersion a b X) (h : t ∈ Icc a b) (κ : ℝ) :
    Function.Periodic (potential κ (X t)) (2*π) := by
  have c := d.closed _ h
  have g : Function.Periodic (Flow.curvatureGradient (X t)) (2*π) :=
    arc_cycle c (bend_cycle c)
  intro x
  rw [potential,flux_cycle d h,g,bend_cycle c]
  rfl

theorem potential_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (family a b (fun t => potential κ (X t))) :=
  ((ArcGauge.flux_cont d κ).sub ((ArcGauge.mean_cont d κ).comp continuous_fst)).add
    (d.bend.mul (gradient_space d (j:=2) (slab_equiv.mpr d.spatial)).cont)

theorem cost_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (family a b (fun t => cost κ (X t))) :=
  (((gradient_space d (j:=2) (slab_equiv.mpr d.spatial)).cont.pow 2).add
    (continuous_const.mul (d.bend.pow 2))).sub ((d.bend.pow 4).div_const 2)

theorem flux_derivative (d : EqualFlow a b κ X) (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivAt (tangentFlux κ (X t))
      (density κ (X t) x * ArcGauge.stretch (X t) + dilationRate κ (X t)) x := by
  have v := ((work_integrand d.toImmersion h κ).integral_hasStrictDerivAt 0 x).hasDerivAt
  have f := (coord_x d.toImmersion h x).mul_const (dilationRate κ (X t))
  apply (v.add f).congr_deriv
  rw [d.scale _ h,div_self (stretch_pos d.toImmersion h).ne',one_mul]

theorem potential_d (d : EqualFlow a b κ X) (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivAt (potential κ (X t))
      (ArcGauge.stretch (X t) * cost κ (X t) x + dilationRate κ (X t)) x := by
  apply (((flux_derivative d h x).sub_const (fluxMean κ (X t))).add
    ((bend_d d h x).mul (gradient_d d h x))).congr_deriv
  rw [density,normalSpeed,Flow.force,cost]
  ring

theorem mean_cost (d : EqualFlow a b κ X) (h : t ∈ Icc a b) :
    dilationRate κ (X t) =
      -ArcGauge.stretch (X t) * (∫ y in (0:ℝ)..2*π, cost κ (X t) y) / (2*π) := by
  have c := at_slice (cost_cont d.toImmersion κ) h
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=potential κ (X t))
    (a:=(0:ℝ)) (b:=2*π) (fun y _ => potential_d d h y)
      (((continuous_const.mul c).add continuous_const).intervalIntegrable 0 (2*π))
  have p := potential_periodic d.toImmersion h κ 0
  rw [zero_add] at p
  rw [p,sub_self,intervalIntegral.integral_add (f:=fun y => ArcGauge.stretch (X t) * cost κ (X t) y)
    ((continuous_const.mul c).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at v
  apply (eq_div_iff cycle_pos.ne').mpr
  linarith

end

/-! ## A semilinear vector equation with scalar diffusion -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}

/-- Lower order terms only require the first three spatial derivatives
and a primitive of an expression of the same order. -/
def remainder (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  (κ * Flow.curvature γ x - 3 * Flow.curvature γ x ^ 3 / 2) • Flow.normal γ x +
    (potential κ γ x - 4 * Flow.curvature γ x * Flow.curvatureGradient γ x) • Flow.tangent γ x

def diffusion (γ : ℝ → ℂ) := (ArcGauge.stretch γ ^ 4)⁻¹

theorem diffusion_cont (d : Immersion a b X) :
    Continuous (fun q : Icc a b => diffusion (X q)) :=
  ((ArcGauge.stretch_cont d).pow 4).inv₀ (fun q => pow_ne_zero _ (stretch_pos d q.property).ne')

theorem diffusion_pos (d : Immersion a b X) (h : t ∈ Icc a b) :
    0 < diffusion (X t) := inv_pos.mpr (pow_pos (stretch_pos d h) _)

theorem remainder_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (family a b (fun t => remainder κ (X t))) := by
  have w := (gradient_space d (j:=2) (slab_equiv.mpr d.spatial)).cont
  exact (((continuous_const.mul d.bend).sub
    ((continuous_const.mul (d.bend.pow 3)).div_const 2)).smul d.normal).add
      (((potential_cont d κ).sub ((continuous_const.mul d.bend).mul w)).smul d.tan)

theorem remainder_periodic (d : Immersion a b X) (h : t ∈ Icc a b) (κ : ℝ) :
    Function.Periodic (remainder κ (X t)) (2*π) := by
  have c := d.closed _ h
  have g : Function.Periodic (Flow.curvatureGradient (X t)) (2*π) :=
    arc_cycle c (bend_cycle c)
  intro x
  rw [remainder,Flow.normal,potential_periodic d h,g,bend_cycle c,tangent_cycle c]
  rfl

theorem fourth_identity (d : EqualFlow a b κ X) (h : t ∈ Icc a b) (x : ℝ) :
    balancedVelocity κ (X t) x =
      remainder κ (X t) x - diffusion (X t) • iteratedDeriv 4 (X t) x := by
  rw [four_x d h,Pi.smul_apply,diffusion,inv_smul_smul₀
    (pow_ne_zero 4 (stretch_pos d.toImmersion h).ne')]
  simp only [remainder,balancedVelocity,normalSpeed,Flow.force,potential,
    Pi.sub_apply,Pi.smul_apply',Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul]
  module

theorem semilinear (d : EqualFlow a b κ X) (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivWithinAt (fun s => X s x)
      (remainder κ (X t) x - diffusion (X t) • iteratedDeriv 4 (X t) x) (Icc a b) t :=
  (d.time t h x).congr_deriv (fourth_identity d h x)

theorem semilinear_inside (d : EqualFlow a b κ X) (h : t ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun s => X s x)
      (remainder κ (X t) x - diffusion (X t) • iteratedDeriv 4 (X t) x) t :=
  (semilinear d (Ioo_subset_Icc_self h) x).hasDerivAt (Icc_mem_nhds h.1 h.2)

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.bend_space
#print axioms MigrationGeometry.Carrier.Smoothing.gradient_slope
#print axioms MigrationGeometry.Carrier.Smoothing.four_x
#print axioms MigrationGeometry.Carrier.Smoothing.potential_d
#print axioms MigrationGeometry.Carrier.Smoothing.mean_cost
#print axioms MigrationGeometry.Carrier.Smoothing.fourth_identity
#print axioms MigrationGeometry.Carrier.Smoothing.semilinear
