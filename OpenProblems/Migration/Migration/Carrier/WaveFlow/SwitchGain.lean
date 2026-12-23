import Migration.Carrier.WaveFlow.IntegratedMass

/-! # Exact pulse trace and the cubic gain in every slow spatial norm -/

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

def gain (l q : ℝ) := sin q * terminalHeight (S.amp l q) (S.A.H (S.amp l q))
def firstTrace (l q : ℝ) := sin q * val (height (S.correction l q)) 0 0
def cubic (l q : ℝ) := l^3 * sin q * S.D q ^ 3 / 6

theorem physical_trace (l N q : ℝ) :
    S.physicalY l N 0 q = N⁻¹*l*sin q*S.D q*initialShape (N*q) +
      N⁻¹*S.gain l q + N⁻¹^2*S.firstTrace l q := by
  have a : val (S.A.main (S.amp l q)) 0 (N*q) =
      S.amp l q * initialShape (N*q) +
      terminalHeight (S.amp l q) (S.A.H (S.amp l q)) := by
    rw [terminalHeight,terminal_mean]
    exact terminal ..
  rw [physicalY,sample,mul_zero,Y,corrected,baseField,linearField]
  simp only [val] at a
  have e := trace (S.correction l q) (N*q)
  unfold val at e
  rw [val,map_add,Graph.sc_view,a,e,gain,firstTrace,val]
  unfold amp
  ring

theorem firstTrace_size (j : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤S.δ → ∀ q ∈ S.K,
    |iteratedDeriv j (S.firstTrace l) q| ≤ C * |l| := by
  let F := fun y : ℝ × ℝ => S.firstTrace y.1 y.2
  have z (q : ℝ) : F (0,q) = 0 := by
    simp [F,firstTrace,correction,(S.run.at_zero q).1,val,height]
  have w (l : ℝ) (hl : |l|≤S.δ) (q : ℝ) (hq : q∈S.K) : ContDiffAt ℝ ∞ F (l,q) := by
    have v := Law.heat.run.contDiff.contDiffAt.comp (l,q) (S.run.smooth hl hq).1.fst
    exact (contDiffAt_snd.sin).mul ((view (-0) 0).contDiff.contDiffAt.comp (l,q) v)
  simpa only [horizontal,F,Real.norm_eq_abs] using slow_size S.run.compact S.run.pos w z j

theorem vanish (l N q : ℝ) (i : S.D q=0) (k : deriv S.D q=0) (t : ℝ) :
    S.physicalY l N t q = 0 ∧ S.physicalV l N t q = 0 ∧
      S.gain l q = 0 ∧ S.firstTrace l q = 0 := by
  have z := S.run.off l i k
  simp [physicalY,physicalV,gain,firstTrace,sample,Y,V,corrected,baseField,linearField,
    data,correction,z.1,z.2,amp,i,Pattern.main,Pattern.rho,pulse,fraction,dv,height,val,
    terminalHeight,terminal_mean]

end Patch
end Slow

end

/-! ## One fifth-order estimate for every fixed spatial derivative of the slow gain -/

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

def EvenData : Prop := ∃ H : ℝ → Data, H 0 = base ∧ Analytic H ∧ S.A.H = fun a => H (a^2)

def scaledGain (H : ℝ → Data) (z : ℝ × ℝ) := sin z.2 * S.D z.2 ^ 3 *
  (offset (H (z.1*S.D z.2^2)).1 - 1/6)

theorem scaled_at_zero {H : ℝ → Data} (i : H 0=base) (q : ℝ) :
    S.scaledGain H (0,q) = 0 := by
  simp [scaledGain,i,cubic_offset]

theorem scaled_smooth {H : ℝ → Data} {z : ℝ × ℝ}
    (i : ContDiffAt ℝ ω H (z.1 * S.D z.2 ^ 2)) :
    ContDiffAt ℝ ∞ (S.scaledGain H) z := by
  have a := (S.run.d.comp (contDiff_snd (E:=ℝ))).contDiffAt (x:=z)
  have v := (i.of_le (by simp : ∞ ≤ (ω:ℕ∞ω))).comp z
    (f:=fun y => y.1 * S.D y.2 ^ 2) (contDiffAt_fst.mul (a.pow 2))
  have u := (view 0 0).contDiff.contDiffAt.comp z
    (Law.heat.run.contDiff.contDiffAt.comp z v.fst)
  exact (contDiffAt_snd.sin.mul (a.pow 3)).mul (u.sub contDiffAt_const)

theorem scaled_eq {H : ℝ → Data} (i : S.A.H = fun a => H (a^2)) (l q : ℝ) :
    S.gain l q - S.cubic l q = l^3*S.scaledGain H (l^2,q) := by
  rw [gain,cubic,scaledGain,terminalHeight,terminal_mean,i,amp,mul_pow]
  simp only [mul_pow]
  ring

theorem fifth_bound (a : S.EvenData) :
    ∃ η : ℝ, 0<η ∧ ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤η → ∀ q ∈ S.K,
      |iteratedDeriv j (fun x => S.gain l x - S.cubic l x) q| ≤ C * |l|^5 := by
  obtain ⟨H,i,d,e⟩ := a
  have m : ∀ q ∈ S.K, ∀ᶠ z in 𝓝 ((0:ℝ),q), ContDiffAt ℝ ∞ (S.scaledGain H) z := by
    intro q _
    have c : Continuous (fun z : ℝ × ℝ => z.1*S.D z.2^2) :=
      continuous_fst.mul ((S.run.d.continuous.comp continuous_snd).pow 2)
    have w : Tendsto (fun z : ℝ × ℝ => z.1*S.D z.2^2) (𝓝 (0,q)) (𝓝 0) := by
      simpa using c.tendsto (0,q)
    filter_upwards [w.eventually (d.eventually (by simp))] with z v
    exact S.scaled_smooth v
  obtain ⟨δ,p,b⟩ := uniform_window S.run.compact (P:=fun z => ContDiffAt ℝ ∞ (S.scaledGain H) z) m
  refine ⟨Real.sqrt δ,Real.sqrt_pos.mpr p,fun j => ?_⟩
  obtain ⟨C,c,g⟩ := slow_size S.run.compact p b (S.scaled_at_zero i) j
  refine ⟨C,c,fun l hl q hq => ?_⟩
  have v : |l^2| ≤ δ := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans_eq (Real.sq_sqrt p.le)
  have w := g (l^2) v q hq
  rw [horizontal,Real.norm_eq_abs,abs_pow] at w
  simp only [S.scaled_eq e,iteratedDeriv_const_mul_field,abs_mul,abs_pow]
  apply (mul_le_mul_of_nonneg_left w (by positivity : 0≤ |l|^3)).trans_eq
  ring

end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.physical_trace
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.firstTrace_size
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.vanish
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.fifth_bound
