import Migration.Carrier.WaveFlow.MovingEvaluation

/-! # Sampling the two-scale profiles in the original variables -/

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

/-- Positions where the sine scale is regular and its logarithmic derivative
agrees locally with the prescribed smooth coefficient. -/
def Side (q : ℝ) : Prop := q ∈ interior S.K ∧ sin q ≠ 0 ∧
  ∀ᶠ y in 𝓝 q, sin y * S.β y = cos y

theorem Side.near {S : Patch} (b : S.Side q) : ∀ᶠ y in 𝓝 q, S.Side y := by
  filter_upwards [isOpen_interior.eventually_mem b.1,
    (continuous_sin.continuousAt.eventually_ne b.2.1),eventually_eventually_nhds.mpr b.2.2]
    with y i j k
  exact ⟨i,j,k⟩

theorem Side.scale {S : Patch} (b : S.Side q) : HasDerivAt sin (sin q*S.β q) q := by
  rw [b.2.2.self_of_nhds]
  exact Real.hasDerivAt_sin _

theorem inverse (n : 1≤N) : |N⁻¹|≤1 := by
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le n))]
  exact inv_le_one_of_one_le₀ n

/-- The height, angular slope, density perturbation, and current in physical time. -/
def physicalY (l N t q : ℝ) := N⁻¹ * (sin q * sample S.Y l N (N^2*t) q)
def physicalZ (l N t q : ℝ) := sin q * sample S.slope l N (N^2*t) q
def physicalV (l N t q : ℝ) := sample S.V l N (N^2*t) q
def physicalI (d : Field) (l N t q : ℝ) :=
  N * (sin q ^ 2 * sample (S.current d) l N (N^2*t) q)

def physicalB (d : Field) (l N t q : ℝ) := sample (strain d) l N (N^2*t) q
def physicalD (d : Field) (l N t q : ℝ) := 1+sample d l N (N^2*t) q

theorem height_q (a : |l|≤S.δ) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    HasDerivAt (S.physicalY l N t) (S.physicalZ l N t q) q := by
  have v := interior_subset b.1
  have i := (zero_lt_one.trans_le n).ne'
  have z := scaled_q (S.Y_small.smooth _ a _ (inverse n) _ v) (N^2*t) b.scale i
  have e : fast S.Y l N (N^2*t) q = sample S.X l N (N^2*t) q :=
    (S.Y_x l N⁻¹ q (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) k) _).deriv
  apply (z.const_mul N⁻¹).congr_deriv
  rw [e]
  simp only [physicalZ,sample,slope,drift,val,map_add,Graph.sc_view]
  field_simp

theorem slope_q (a : |l|≤S.δ) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    HasDerivAt (S.physicalZ l N t) (N*sin q * sample S.bend l N (N^2*t) q) q := by
  have v := interior_subset b.1
  have z := scaled_q (S.slope_small.smooth _ a _ (inverse n) _ v) (N^2*t) b.scale
    (zero_lt_one.trans_le n).ne'
  have e : fast S.slope l N (N^2*t) q = sample S.slopeX l N (N^2*t) q :=
    (S.slope_x a (inverse n) v (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) k) _).deriv
  apply z.congr_deriv
  rw [e]
  simp only [sample,bend,drift,val,map_add,Graph.sc_view]

end Patch
end Slow

end

/-! ## The exact middle equation and physical charge in the original time and angle -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
open Diagonal
variable {S : Patch} {l N q : ℝ}
variable {d : Field} {ε : ℝ}
namespace Positive
variable (p : S.Positive d ε)
include p

theorem strain_q (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    HasDerivAt (fun y => sin y ^ 2 * physicalB d l N t y)
      (S.physicalI d l N t q / (1+S.physicalV l N t q)) q := by
  have i := interior_subset b.1
  have u := inverse n
  have w := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) k
  have v := mass_q ((strain_small p.small).smooth _ hl _ u _ i) (N^2*t)
    b.scale (zero_lt_one.trans_le n).ne'
  apply v.congr_deriv
  have g := p.mass_pos hl u i w (N*q)
  simp only [physicalI,physicalV,fast,sample,p.toRatio.current_exact hl u i w]
  apply (eq_div_iff g.ne').mpr
  ring

theorem flux_q (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (t : ℝ) :
    HasDerivAt (S.physicalI d l N t)
      (N^2*sin q^2*(fast (S.current d) l N (N^2*t) q +
        N⁻¹ * sample (massJet S.β (S.current d)) l N (N^2*t) q)) q := by
  have w := p.toRatio.current_small.smooth l hl _ (inverse n) _ (interior_subset b.1)
  apply ((mass_q w (N^2*t) b.scale (zero_lt_one.trans_le n).ne').const_mul N).congr_deriv
  ring

theorem physical_root (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    Real.sqrt (1+2*physicalB d l N t q) = physicalD d l N t q :=
  p.root hl (inverse n) (interior_subset b.1)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) k) _

theorem physical_ratio (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (t : ℝ) :
    physicalD d l N t q * (sin q^2 + S.physicalZ l N t q^2) - sin q^2 =
      sin q^2 * S.physicalV l N t q := by
  have e := p.toRatio.value hl (inverse n) (interior_subset b.1) (N^2*t) (N*q)
  simp only [physicalD,physicalV,physicalZ,sample]
  linear_combination sin q ^ 2 * e

end Positive
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.height_q
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.slope_q
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.strain_q
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.flux_q
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.physical_ratio
