import Migration.Carrier.WaveFlow.SampledHeight

/-! # The exact charge identity and integrated density bound in equation (4.6) -/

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

def rate (d : Field) (l N q t : ℝ) := deriv (S.physicalI d l N t) q

def defect (d : Field) (l N q t : ℝ) :=
  N^2*sin q^2 * massRem S.β (S.current d) l N⁻¹ q (N^2*t) (N*q)

def charge (l N q t : ℝ) := sin q^2 * S.physicalV l N t q

def massError (d : Field) (l N t q : ℝ) :=
  (∫ u in Iic t, S.rate d l N q u) -
    (physicalD d l N t q*(sin q^2 + S.physicalZ l N t q^2) - sin q^2)

theorem charge_cont (l N q : ℝ) : Continuous (S.charge l N q) :=
  continuous_const.mul (Past.continuous_jet 0 N (N*q) (S.V (l,N⁻¹,q)))

theorem charge_limit (l q : ℝ) (n : 0<N) : Tendsto (S.charge l N q) atBot (𝓝 0) := by
  have u := (Past.limit (S.V (l,N⁻¹,q)) (N*q) n).const_mul (sin q^2)
  rw [mul_zero] at u
  exact u

theorem defect_integrable (d : Field) (l q : ℝ) (n : 0<N) (k : t≤0) :
    IntegrableOn (S.defect d l N q) (Iic t) := by
  have i := Past.integrable_fast (rem (S.current d) l N⁻¹ q) (N*q) n k
  have b (h : ℝ) := Past.integrable_value (massJet S.β (S.current d) (l,h,q)) (N*q) n k
  exact Integrable.const_mul ((Integrable.neg i).sub
    (Integrable.const_mul (Integrable.sub (b N⁻¹) (b 0)) N⁻¹)) _

namespace Positive
variable {S} {d : Field} {ε : ℝ} (p : S.Positive d ε)
include p

theorem rate_integrable (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    IntegrableOn (S.rate d l N q) (Iic t) := by
  have i := zero_lt_one.trans_le n
  have j := Past.integrable_fast (S.current d (l,N⁻¹,q)) (N*q) i k
  have g := Past.integrable_value (massJet S.β (S.current d) (l,N⁻¹,q)) (N*q) i k
  have e : S.rate d l N q = fun u => N^2*sin q^2 *
      (fast (S.current d) l N (N^2*u) q + N⁻¹ * sample (massJet S.β (S.current d)) l N (N^2*u) q) :=
    funext fun u => (p.flux_q hl n b u).deriv
  rw [e]
  exact Integrable.const_mul (Integrable.add j (Integrable.const_mul g _)) _

end Positive
end Patch
end Slow

end

/-! ## The exact integral identity and quadratic error through the switching time -/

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

theorem charge_time (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (k : t<0) :
    HasDerivAt (S.charge l N q) (S.rate d l N q t + S.defect d l N q t) t := by
  have i := zero_lt_one.trans_le n
  have w := mul_neg_of_pos_of_neg (sq_pos_of_pos i) k
  have u := S.density_time (hl.trans p.le) (interior_subset b.1) N⁻¹ w (N*q)
  apply ((u.differentiableAt.hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul (N^2))).const_mul (sin q^2)).congr_deriv
  rw [rate,(p.flux_q hl n b t).deriv,defect,p.toRatio.density_remainder hl b.1 _ w]
  simp only [sample,fast]
  ring

theorem mass_error_eq (hl : |l|≤ε) (n : 1≤N) (b : S.Side q) (k : t≤0) :
    S.massError d l N t q = -(∫ u in Iic t, S.defect d l N q u) := by
  have i := zero_lt_one.trans_le n
  have e := p.rate_integrable hl n b k
  have f := S.defect_integrable d l q i k
  have g := integral_Iic_of_hasDerivAt_of_tendsto
    (f:=S.charge l N q) (f':=fun u => S.rate d l N q u + S.defect d l N q u)
    (S.charge_cont l N q).continuousWithinAt (a:=t)
    (fun u hu => p.charge_time hl n b (lt_of_lt_of_le hu k))
    (Integrable.add e f) (S.charge_limit l q i)
  rw [integral_add e f,sub_zero] at g
  rw [massError,p.physical_ratio hl n b t,←charge,←g]
  ring

theorem defect_bound :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε → ∀ N : ℝ, 1≤N → ∀ q : ℝ, S.Side q → ∀ t : ℝ, t≤0 →
      |S.defect d l N q t| ≤ C * |l| * Real.exp (N^2/2*t) := by
  obtain ⟨C,c,e⟩ := p.toRatio.current_small.mass_remainder S.run.compact p.pos S.run.b
  refine ⟨C,c,fun l hl N n q b t k => ?_⟩
  have i := zero_lt_one.trans_le n
  have w := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) k
  have s : sin q ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq q,sq_nonneg (cos q)]
  have j := mul_le_of_le_one_right (sq_nonneg N) s
  rw [defect,abs_mul,abs_of_nonneg (by positivity : 0≤N^2*sin q^2)]
  apply (mul_le_mul j (e l hl _ (inverse n) q (interior_subset b.1) _ w (N*q))
    (abs_nonneg _) (sq_nonneg _)).trans_eq
  rw [div_mul_eq_mul_div]
  unfold decayFactor
  field_simp

theorem physical_mass_bound :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε → ∀ N : ℝ, 1≤N → ∀ q : ℝ, S.Side q → ∀ t : ℝ, t≤0 →
      |S.massError d l N t q| ≤ C * |l| * N⁻¹ ^ 2 * Real.exp (N^2*t/2) := by
  obtain ⟨C,c,e⟩ := p.defect_bound
  refine ⟨2*C,by positivity,fun l hl N n q b t k => ?_⟩
  have i := zero_lt_one.trans_le n
  rw [p.mass_error_eq hl n b k,abs_neg]
  apply (Past.integral_bound (by positivity : 0<N^2/2) (S.defect_integrable d l q i k)
    (fun u hu => e l hl N n q b u (hu.trans k))).trans_eq
  rw [div_mul_eq_mul_div]
  field_simp

end Positive
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.charge_limit
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.defect_integrable
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.rate_integrable
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.mass_error_eq
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.physical_mass_bound
