import Migration.Carrier.WaveFlow.PhysicalFields

/-! # Physical height residual, integrability and decay on the entire past -/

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

def heightError (d : Field) (l N t q : ℝ) :=
  deriv (fun u => S.physicalY l N u q) t + deriv (S.physicalZ l N t) q +
    S.physicalY l N t q - 2*physicalB d l N t q*cos q*S.physicalZ l N t q / sin q +
    2*physicalB d l N t q*deriv (S.physicalZ l N t) q

theorem physical_time (a : |l|≤S.δ) (n : 1≤N) (b : S.Side q) (k : t<0) :
    HasDerivAt (fun u => S.physicalY l N u q) (N*sin q*sample S.speed l N (N^2*t) q) t := by
  have i := zero_lt_one.trans_le n
  have j := S.height_time a (interior_subset b.1) N⁻¹
    (mul_neg_of_pos_of_neg (sq_pos_of_pos i) k) (N*q)
  apply (((j.comp t ((hasDerivAt_id' t).const_mul (N^2))).const_mul
    (sin q)).const_mul N⁻¹).congr_deriv
  unfold sample
  field_simp

theorem strain_square (d : Field) (z : Point) (r x : ℝ) :
    (1+val (d z) r x)^2 = 1+2*val (strain d z) r x := by
  simp only [strain,val,map_add,Graph.sc_view,view_times]
  ring

theorem height_error_eq (d : Field) (a : |l|≤S.δ) (n : 1≤N) (b : S.Side q) (k : t<0) :
    S.heightError d l N t q = N*sin q * sample (S.vertical d) l N (N^2*t) q := by
  have i := zero_lt_one.trans_le n
  have s := b.2.1
  rw [heightError,(S.physical_time a n b k).deriv,(S.slope_q a n b k.le).deriv,
    ← b.2.2.self_of_nhds]
  simp only [physicalB,physicalY,physicalZ,sample,vertical_value,strain_square]
  field_simp
  ring

namespace Positive
variable {S} {d : Field} {ε : ℝ} (p : S.Positive d ε)
include p

theorem physical_height_bound :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε → ∀ N : ℝ, 1≤N → ∀ q : ℝ, S.Side q → ∀ t : ℝ, t<0 →
      |S.heightError d l N t q| ≤ C * |l| * N⁻¹ * Real.exp (N^2*t/2) := by
  obtain ⟨C,c,e⟩ := p.toRatio.vertical_small.remainder S.run.compact p.pos
  refine ⟨C,c,fun l hl N n q b t k => ?_⟩
  have i := zero_lt_one.trans_le n
  have w := mul_neg_of_pos_of_neg (sq_pos_of_pos i) k
  have j := interior_subset b.1
  have g := (e l hl _ (inverse n) q j _ w.le (N*q)).1
  rw [p.toRatio.height_remainder hl j _ w] at g
  rw [S.height_error_eq d (hl.trans p.le) n b k,abs_mul,abs_mul,abs_of_pos i]
  apply (mul_le_mul (mul_le_of_le_one_right i.le (abs_sin_le_one q)) g (abs_nonneg _) i.le).trans_eq
  unfold decayFactor
  field_simp

end Positive
end Patch
end Slow

end

/-! ## Absolute integrability on the entire past and the factor from the time dilation -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Past
variable {N : ℝ}

theorem limit (v : Waves) (x : ℝ) (n : 0<N) :
    Tendsto (fun t => val v (N^2*t) x) atBot (𝓝 0) := by
  have p : 0<N^2/2 := by positivity
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot p)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g:=fun t => Real.exp (N^2/2*t)*‖v‖)
  · filter_upwards [eventually_le_atBot 0] with t ht
    rw [Real.norm_eq_abs,div_mul_eq_mul_div]
    exact at_bound (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) ht) v x
  · simpa using h.mul_const ‖v‖

theorem continuous_jet (j : ℕ) (N x : ℝ) (v : Waves) :
    Continuous (fun t => jet j (-(N^2*t)) x v) := by
  have c : Continuous (fun t => (-(N^2*t),x)) := by fun_prop
  change Continuous (fun t => (read j (-(N^2*t)) x v).re)
  have h := (read_cont j v).comp c
  have i := Complex.continuous_re.comp h
  simp only [Function.comp_def] at i
  exact i

theorem integrable_jet (j : ℕ) (v : Waves) (x : ℝ) (n : 0<N) (k : t≤0) :
    IntegrableOn (fun u => jet j (-(N^2*u)) x v) (Iic t) := by
  have p : 0<N^2/2 := by positivity
  have g := Integrable.mul_const (integrableOn_exp_mul_Iic p t) (j.factorial * ‖v‖)
  apply g.mono' (continuous_jet j N x v).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iic (a:=t))] with u hu
  have d := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (le_trans (mem_Iic.mp hu) k)
  rw [Real.norm_eq_abs,div_mul_eq_mul_div,←mul_assoc]
  have e := jet_bound j (-(N^2*u)) x v
  rw [fall_eq (neg_nonneg.mpr d),neg_neg] at e
  exact e

theorem integrable_value (v : Waves) (x : ℝ) (n : 0<N) (k : t≤0) :
    IntegrableOn (fun u => val v (N^2*u) x) (Iic t) :=
  integrable_jet 0 v x n k

theorem integrable_fast (v : Waves) (x : ℝ) (n : 0<N) (k : t≤0) :
    IntegrableOn (fun u => deriv (val v (N^2*u)) x) (Iic t) := by
  have e (u : ℝ) : deriv (val v (N^2*u)) x = jet 1 (-(N^2*u)) x v :=
    (jet_deriv 0 _ _ _).deriv
  simp only [e]
  exact integrable_jet 1 v x n k

theorem integral_bound {f : ℝ → ℝ} {a C : ℝ} (p : 0<a)
    (d : IntegrableOn f (Iic t)) (b : ∀ u ≤ t, |f u| ≤ C*Real.exp (a*u)) :
    |∫ u in Iic t, f u| ≤ C*(Real.exp (a*t)/a) := by
  rw [←Real.norm_eq_abs,←integral_exp_mul_Iic p,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on (Integrable.norm d)
    (Integrable.const_mul (integrableOn_exp_mul_Iic p t) C) measurableSet_Iic
  intro u hu
  rw [Real.norm_eq_abs]
  exact b u hu

end Past
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.height_error_eq
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.physical_height_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Past.limit
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Past.integrable_fast
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Past.integral_bound
