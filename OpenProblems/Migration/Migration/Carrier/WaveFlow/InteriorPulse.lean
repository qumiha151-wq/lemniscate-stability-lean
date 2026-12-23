import Migration.Carrier.WaveFlow.SwitchGain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Uniform interior pulse with physical residuals and switching trace -/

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

theorem extend_scale {K : Set ℝ} (k : IsCompact K) (off : ∀ q ∈ K, sin q ≠ 0) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ ∀ q ∈ K, ∀ᶠ y in 𝓝 q, sin y * β y = cos y := by
  have c : Continuous (fun y => sin y^2) := continuous_sin.pow 2
  obtain ⟨a,p,h⟩ := k.exists_forall_le' c.continuousOn
    (fun q i => sq_pos_of_ne_zero (off q i))
  let extra := fun y => Real.smoothTransition (1 - sin y^2 / (a/2))
  have w : ContDiff ℝ ∞ extra := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_sin.pow 2).div_const _))
  have j (y : ℝ) : sin y^2 + extra y ≠ 0 := by
    by_cases i : sin y = 0
    · simp [extra,i,Real.smoothTransition.one_of_one_le]
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero i) (Real.smoothTransition.nonneg _)).ne'
  refine ⟨fun y => sin y * cos y / (sin y^2+extra y),
    (contDiff_sin.mul contDiff_cos).div ((contDiff_sin.pow 2).add w) j,fun q i => ?_⟩
  have u : a/2 < sin q^2 := by linarith [h q i]
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds u)] with y hy
  have z : a/2 < sin y^2 := hy
  have e : extra y=0 := Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0<a/2)).mpr (by linarith)))
  rw [←mul_div_assoc]
  apply (div_eq_iff (j y)).mpr
  rw [e]
  ring

theorem Positive.restrict {S : Patch} {d : Field} {ε η : ℝ} (p : S.Positive d ε)
    (i : 0<η) (h : η≤ε) : S.Positive d η :=
  ⟨⟨i,h.trans p.le,p.small.restrict h,fun l hl => p.equation l (hl.trans h)⟩,
    fun l hl => p.half l (hl.trans h)⟩

structure Interior (D : ℝ → ℝ) (K : Set ℝ) (d : Field) (ε : ℝ) : Prop extends S.Positive d ε where
  shape : S.D = D
  side : ∀ q ∈ K, S.Side q
  branch : S.EvenData
  gain_bound : ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε → ∀ q ∈ K,
    |iteratedDeriv j (fun x => S.gain l x - S.cubic l x) q| ≤ C * |l|^5

theorem interior_pulse {D : ℝ → ℝ} (a : ContDiff ℝ ∞ D)
    {K : Set ℝ} (k : IsCompact K) (off : ∀ q ∈ K, sin q ≠ 0) :
    ∃ (S : Patch) (d : Field) (ε : ℝ), S.Interior D K d ε := by
  obtain ⟨β,b,s⟩ := extend_scale k off
  obtain ⟨H,h,m,v⟩ := Auxiliary.branch
  obtain ⟨A,g⟩ := Pattern.realize H m v
  obtain ⟨S,d,δ,r,u,w,t,p⟩ := prepare A a b k
  have e : S.EvenData := ⟨H,h,m,by rw [r,g]⟩
  obtain ⟨η,i,f⟩ := S.fifth_bound e
  refine ⟨S,d,min δ η,p.restrict (lt_min p.pos i) (min_le_left ..),u,?_,e,?_⟩
  · intro q j
    exact ⟨t j,off q j,by rw [w]; exact s q j⟩
  · intro j
    obtain ⟨C,c,bj⟩ := f j
    exact ⟨C,c,fun _ hl _ hq => bj _ (hl.trans (min_le_right ..)) _ (interior_subset (t hq))⟩

end Patch
end Slow

end

/-! ## A single amplitude window and constant for both basic estimates and the exact trace -/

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
namespace Interior
variable {D : ℝ → ℝ} {K : Set ℝ} {d : Field} {ε : ℝ} (p : S.Interior D K d ε)
include p

theorem residuals :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε → ∀ N : ℝ, 1≤N → ∀ q ∈ K, ∀ t : ℝ, t≤0 →
      HasDerivAt (S.physicalY l N t) (S.physicalZ l N t q) q ∧
      HasDerivAt (fun y => sin y ^ 2 * physicalB d l N t y)
        (S.physicalI d l N t q / (1+S.physicalV l N t q)) q ∧
      0 < 1+S.physicalV l N t q ∧
      Real.sqrt (1+2*physicalB d l N t q) = physicalD d l N t q ∧
      IntegrableOn (S.rate d l N q) (Iic t) ∧
      (t<0 → |S.heightError d l N t q| ≤ C * |l| * N⁻¹ * Real.exp (N^2*t/2)) ∧
      |S.massError d l N t q| ≤ C * |l| * N⁻¹ ^ 2 * Real.exp (N^2*t/2) := by
  obtain ⟨A,a,h⟩ := p.toPositive.physical_height_bound
  obtain ⟨B,b,g⟩ := p.toPositive.physical_mass_bound
  refine ⟨A+B,by positivity,fun l hl N n q hq t k => ?_⟩
  have i := p.side q hq
  have v := p.toPositive
  have m := zero_lt_one.trans_le n
  refine ⟨S.height_q (hl.trans p.le) n i k,v.strain_q hl n i k,
    v.mass_pos hl (inverse n) (interior_subset i.1)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) k) _,
    v.physical_root hl n i k,v.rate_integrable hl n i k,fun u => ?_,?_⟩
  · apply (h l hl N n q i t u).trans
    gcongr
    exact le_add_of_nonneg_right b.le
  · apply (g l hl N n q i t k).trans
    gcongr
    exact le_add_of_nonneg_left a.le

theorem at_switch (l N q : ℝ) :
    S.physicalY l N 0 q = N⁻¹*l*sin q*D q*initialShape (N*q) +
      N⁻¹*S.gain l q + N⁻¹^2*S.firstTrace l q := by
  rw [S.physical_trace,p.shape]

end Interior
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.extend_scale
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.interior_pulse
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Interior.residuals
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Interior.at_switch
