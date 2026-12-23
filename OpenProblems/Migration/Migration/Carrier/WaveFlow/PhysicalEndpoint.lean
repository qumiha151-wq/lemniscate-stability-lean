import Migration.Carrier.WaveFlow.TimeBootstrap

/-! # Both original equations up to the switch with the one-sided time derivative -/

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
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
open Diagonal
variable (S : Patch) {l N q : ℝ}
open Time

/-- Equation (4.6), with the left time derivative at the switch. -/
def closedHeight (d : Field) (l N t q : ℝ) :=
  derivWithin (fun u => S.physicalY l N u q) (Iic 0) t + deriv (S.physicalZ l N t) q +
    S.physicalY l N t q - 2*physicalB d l N t q*cos q*S.physicalZ l N t q / sin q +
    2*physicalB d l N t q*deriv (S.physicalZ l N t) q

theorem closed_agrees (d : Field) (l N q : ℝ) (k : t<0) :
    S.closedHeight d l N t q = S.heightError d l N t q := by
  rw [closedHeight,derivWithin_of_mem_nhds (Iic_mem_nhds k)]
  rfl

theorem physical_closed_time (a : |l|≤S.δ) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    HasDerivWithinAt (fun u => S.physicalY l N u q)
      (N*sin q*sample S.speed l N (N^2*t) q) (Iic 0) t := by
  rcases k.eq_or_lt with rfl|i
  · have w : Continuous (fun u => S.physicalY l N u q) :=
      continuous_const.mul (continuous_const.mul
        (Past.continuous_jet 0 N (N*q) (S.Y (l,N⁻¹,q))))
    have v : Continuous (fun u => N*sin q * sample S.speed l N (N^2*u) q) :=
      continuous_const.mul (Past.continuous_jet 0 N (N*q) (S.speed (l,N⁻¹,q)))
    apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Iio 0)
      (fun _ i => (S.physical_time a n b i).differentiableAt.differentiableWithinAt)
      w.continuousWithinAt self_mem_nhdsWithin
    exact v.continuousWithinAt.tendsto.congr'
      (Eventually.mono self_mem_nhdsWithin fun u hu => (S.physical_time a n b hu).deriv.symm)
  exact (S.physical_time a n b i).hasDerivWithinAt

theorem closed_height_eq (d : Field) (a : |l|≤S.δ) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    S.closedHeight d l N t q = N*sin q * sample (S.vertical d) l N (N^2*t) q := by
  have i := zero_lt_one.trans_le n
  have s := b.2.1
  rw [closedHeight,(S.physical_closed_time a n b k).derivWithin (uniqueDiffOn_Iic 0 _ k),
    (S.slope_q a n b k).deriv,←b.2.2.self_of_nhds]
  simp only [physicalB,physicalY,physicalZ,sample,vertical_value,strain_square]
  field_simp
  ring

def samplePoint (l N q : ℝ) : Space := ((l,N⁻¹,q),N*q)

def fastHeight (d : Field) (l N q r : ℝ) := S.closedHeight d l N (r/N^2) q
def fastMass (d : Field) (l N q r : ℝ) := S.massError d l N (r/N^2) q

theorem fast_height_eq (d : Field) (a : |l|≤S.δ) (n : 1≤N) (b : S.Side q) :
    EqOn (S.fastHeight d l N q)
      (fun r => N*sin q * value (S.vertical d) (samplePoint l N q) r) (Iic 0) := by
  intro r hr
  have i := zero_lt_one.trans_le n
  rw [fastHeight,S.closed_height_eq d a n b (div_nonpos_of_nonpos_of_nonneg hr (sq_nonneg N)),
    mul_div_cancel₀ _ (by positivity : N^2≠0)]
  rfl

end Patch
end Slow

end

/-! ## Differentiating the improper mass integral in fast time on the closed half-line -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
open Diagonal
variable (S : Patch) {l N q : ℝ}
open Time

theorem defect_cont (d : Field) (l N q : ℝ) :
    Continuous (S.defect d l N q) := by
  have i := Past.continuous_jet 1 N (N*q) (rem (S.current d) l N⁻¹ q)
  have e (h : ℝ) := Past.continuous_jet 0 N (N*q) (massJet S.β (S.current d) (l,h,q))
  have u (v : Waves) (r : ℝ) (x : ℝ) :
      deriv (val v r) x = jet 1 (-r) x v := (jet_deriv 0 _ _ _).deriv
  unfold defect
  simp only [massRem,u]
  exact continuous_const.mul (i.neg.sub (continuous_const.mul ((e _).sub (e _))))

theorem rescaled_primitive {F : ℝ → ℝ} (h : Continuous F) (a : IntegrableOn F (Iic 0))
    (N : ℝ) (k : r≤0) :
    HasDerivWithinAt (fun v => -(∫ u in Iic (v/N^2), F u))
      (-(F (r/N^2))/N^2) (Iic 0) r := by
  have i : EqOn (fun v => -(∫ u in Iic (v/N^2), F u))
      (fun v => -(∫ u in Iic 0, F u) - ∫ u in (0:ℝ)..(v/N^2), F u) (Iic 0) := by
    intro v hv
    dsimp only
    have b : v/N^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv (sq_nonneg N)
    have e := setIntegral_union (Iic_disjoint_Ioc (le_refl (v/N^2))) measurableSet_Ioc
      (a.mono_set (Iic_subset_Iic.mpr b)) (a.mono_set (Ioc_subset_Iic_self (a:=v/N^2)))
    rw [Iic_union_Ioc_eq_Iic b] at e
    rw [e,intervalIntegral.integral_symm,intervalIntegral.integral_of_le b]
    ring
  have d := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (0:ℝ) (r/N^2))
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  have g := d.comp r ((hasDerivAt_id' r).div_const (N^2))
  apply HasDerivWithinAt.congr _ i (i k)
  apply (g.const_sub _).hasDerivWithinAt.congr_deriv
  ring

namespace Positive
variable {S} {d : Field} {ε : ℝ} (p : S.Positive d ε)
include p

theorem fast_mass_deriv (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (k : r≤0) :
    HasDerivWithinAt (S.fastMass d l N q)
      (-(sin q^2)*massRem S.β (S.current d) l N⁻¹ q r (N*q)) (Iic 0) r := by
  have i := zero_lt_one.trans_le n
  have a := rescaled_primitive (S.defect_cont d l N q) (S.defect_integrable d l q i le_rfl) N k
  have e : EqOn (S.fastMass d l N q) (fun v => -(∫ u in Iic (v/N^2), S.defect d l N q u))
      (Iic 0) := fun _ h => p.mass_error_eq hl n b (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg N))
  apply (a.congr e (e k)).congr_deriv
  rw [defect,mul_div_cancel₀ _ (by positivity : N^2≠0)]
  field_simp

theorem inside_sample (hl : |l|<ε) (n : 1<N) (b : S.Side q) :
    p.domain.inside (samplePoint l N q) := by
  refine ⟨hl,?_,b.1⟩
  change |N⁻¹|<1
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans n))]
  exact inv_lt_one_of_one_lt₀ n

theorem fast_mass_eq (hl : |l|<ε) (n : 1<N) (b : S.Side q) :
    EqOn (derivWithin (S.fastMass d l N q) (Iic 0))
      (fun r => -(sin q^2) * Time.error (massRHS S d) (samplePoint l N q) r) (Iic 0) := by
  intro r hr
  dsimp only
  rw [(p.fast_mass_deriv hl.le n.le b hr).derivWithin (uniqueDiffOn_Iic 0 _ hr),
    p.mass_residual _ (p.inside_sample hl n b) _ hr]
  rfl

end Positive
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.physical_closed_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.fast_height_eq
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.rescaled_primitive
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.fast_mass_deriv
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.fast_mass_eq
