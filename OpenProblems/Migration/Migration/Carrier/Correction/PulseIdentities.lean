import Migration.Carrier.Correction.Polarization

/-! # Exact pulse identities up to the closed time endpoint and across both turns -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}
variable {R G : ℝ → ℝ} {S : Band} {t q : ℝ}
open Pulse Pulse.Fold
namespace Input
variable {f : ℝ → ℝ}

theorem primitive (c : ContinuousOn f (Iic 0)) (h : IntegrableOn f (Iic 0)) (b : t≤0) :
    HasDerivWithinAt (fun u => ∫ v in Iic u, f v) (f t) (Iic 0) t := by
  let g (x : ℝ) := f (min x 0)
  have d : Continuous g := c.comp_continuous (continuous_id'.min continuous_const)
    (fun x => min_le_right x 0)
  have a (u : ℝ) (s : u≤0) :
      (∫ v in Iic u, f v) = (∫ v in (0:ℝ)..u, g v) + ∫ v in Iic (0:ℝ), f v := by
    rw [←sub_eq_iff_eq_add,intervalIntegral.integral_Iic_sub_Iic h
      (h.mono_set (Iic_subset_Iic.mpr s))]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge s]
    exact fun x hx => by simp [g,min_eq_left hx.2]
  have z := intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable 0 t)
    (d.stronglyMeasurable.stronglyMeasurableAtFilter) d.continuousAt
  rw [show g t=f t by simp [g,min_eq_left b]] at z
  exact ((z.add_const _).hasDerivWithinAt).congr a (a t b)

theorem physical_time {w : ℝ → ℝ} {g : Profile} (d : Fast F.ε w g)
    (a : |l|≤F.ε/2) (n : 2≤N) (q : ℝ) :
    ContDiffOn ℝ ∞ (fun u => g l N u q) (Iic 0) := by
  obtain ⟨_,_,h⟩ := d 0
  have r : N^2≠0 := pow_ne_zero _ (by linarith)
  have z := (h l a N n q).1.comp (f:=fun u => N^2*u)
    (contDiff_const.mul contDiff_id).contDiffOn
    (fun u (b : u≤0) => show N^2*u≤0 from mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) b)
  simp only [Function.comp_def,mul_div_cancel_left₀ _ r] at z
  exact z

theorem time_height (h : Window F N κ) (b : t≤0) (q : ℝ) :
    HasDerivWithinAt (fun u => F.y (amplitude N κ) N u q)
      (derivWithin (fun u => F.y (amplitude N κ) N u q) (Iic 0) t) (Iic 0) t :=
  ((physical_time (F:=F) F.fast_y h.pulse h.large q).differentiableOn (by simp) t b).hasDerivWithinAt

end Input

end

/-! ## Time derivative of the physical pulse mass plus its integrated residual -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}
variable {R G : ℝ → ℝ} {S : Band} {t q : ℝ}
open Pulse Pulse.Fold
namespace Input
variable {f : ℝ → ℝ}
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal

theorem rate_cont (a : |l|≤F.ε) (n : 1≤N) (q : ℝ) :
    ContinuousOn (fun u => deriv (F.I l N u) q) (Iic 0) := by
  by_cases i : angle q∈F.A.K
  · have e : Continuous (F.S.rate F.d l N (angle q)) := by
      let y := angle q
      have z := F.good.side _ i
      have w : F.S.rate F.d l N y = fun u => N^2*sin y^2 *
          (fast (F.S.current F.d) l N (N^2*u) y +
          N⁻¹ * sample (massJet F.S.β (F.S.current F.d)) l N (N^2*u) y) :=
        funext fun u => (F.good.toPositive.flux_q a n z u).deriv
      have h (v : Waves) (r x : ℝ) :
          deriv (val v r) x = jet 1 (-r) x v := (jet_deriv 0 _ _ _).deriv
      change Continuous (F.S.rate F.d l N y)
      rw [w]
      simp only [fast,h]
      exact continuous_const.mul ((Past.continuous_jet 1 N (N*y) _).add
        (continuous_const.mul (Past.continuous_jet 0 N (N*y) _)))
    exact e.continuousOn.congr (fun u h => (F.I_q a n h (F.chart_of_mem i)).deriv)
  have j (u : ℝ) : deriv (F.I l N u) q = 0 :=
    ((hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
      ((F.A.absent i).mono fun _ e => F.absent_I e l N u)).deriv
  simp only [j]
  exact continuousOn_const

theorem integrated_flux (a : |l|≤F.ε) (n : 1≤N) (b : t≤0) (q : ℝ) :
    HasDerivWithinAt (fun u => F.D l N u q*(sin q^2+F.z l N u q^2) + F.massError l N u q)
      (deriv (F.I l N t) q) (Iic 0) t := by
  have d := primitive (rate_cont a n q) (F.rate_integrable a n le_rfl q) b
  have e (u : ℝ) : F.D l N u q*(sin q^2+F.z l N u q^2) + F.massError l N u q =
      (∫ r in Iic u, deriv (F.I l N r) q) + sin q^2 := by rw [Family.massError]; ring
  simp only [e]
  exact d.add_const _

end Input

end

/-! ## The exact pulse metric and middle law also at the zeros of the unperturbed mass -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}
variable {R G : ℝ → ℝ} {S : Band} {t q : ℝ}
open Pulse Pulse.Fold
namespace Input
variable {f : ℝ → ℝ}

theorem off_turn (F : Family) (s : sin q=0) : angle q ∉ F.A.K :=
  fun i => (Fold.regular (F.chart_of_mem i).1).1 s

theorem divisible (F : Family) (l N t q : ℝ) :
    F.B l N t q = sin q * (F.B l N t q/sin q) := by
  by_cases s : sin q=0
  · rw [F.absent_B (off_turn F s),s,zero_mul]
  exact (mul_div_cancel₀ _ s).symm

theorem root (a : |l|≤F.ε) (n : 1≤N) (b : t≤0) (q : ℝ) :
    F.D l N t q = (1+F.V l N t q) / (1+(F.z l N t q/sin q)^2) ∧
    0<F.D l N t q ∧ F.D l N t q ^ 2 = 1 + 2*F.B l N t q := by
  have i := F.V_pos a n b q
  have p : 0<(1+F.V l N t q) / (1+(F.z l N t q/sin q)^2) := by positivity
  have z : 1+2*F.B l N t q = ((1+F.V l N t q) / (1+(F.z l N t q/sin q)^2))^2 := by
    rw [Family.B,WaveFlow.Auxiliary.factorB,div_pow (1+F.V l N t q)]
    ring
  rw [Family.D,z,Real.sqrt_sq p.le]
  exact ⟨rfl,p,rfl⟩

theorem mass (a : |l|≤F.ε) (n : 1≤N) (b : t≤0) (q : ℝ) :
    F.D l N t q*(sin q^2+F.z l N t q^2) = sin q^2*(1+F.V l N t q) := by
  by_cases i : sin q=0
  · rw [F.absent_z (off_turn F i),i]
    ring
  rw [(root a n b q).1]
  have z : 0<1+(F.z l N t q/sin q)^2 := by positivity
  rw [div_mul_eq_mul_div,div_eq_iff z.ne']
  field_simp

theorem middle (a : |l|≤F.ε) (n : 1≤N) (b : t≤0) (q : ℝ) :
    HasDerivAt (fun y => sin y^2 * F.B l N t y)
      (sin q^2 / (F.D l N t q*(sin q^2+F.z l N t q^2)) * F.I l N t q) q := by
  apply (F.middle a n b q).congr_deriv
  rw [mass a n b]
  by_cases i : sin q = 0
  · rw [F.absent_I (off_turn F i),zero_div,mul_zero]
  have z := F.V_pos a n b q
  field_simp

end Input

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.Input.primitive
#print axioms MigrationGeometry.Carrier.Correction.Input.time_height
#print axioms MigrationGeometry.Carrier.Correction.Input.integrated_flux
#print axioms MigrationGeometry.Carrier.Correction.Input.divisible
#print axioms MigrationGeometry.Carrier.Correction.Input.root
#print axioms MigrationGeometry.Carrier.Correction.Input.mass
#print axioms MigrationGeometry.Carrier.Correction.Input.middle
