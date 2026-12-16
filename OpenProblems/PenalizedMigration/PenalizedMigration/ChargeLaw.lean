import PenalizedMigration.ChargeLocal
import Migration.VariationOperators
import Migration.VariationShift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ}

def shift (a : ℝ) (z : State h) : State h :=
  (shiftSpectrum a z.1,shiftSpectrum a z.2)

def conjugate (z : State h) : State h := (reflect z.1,reflect z.2)

structure Law (N : State h → Spectrum h) : Prop where
  smooth : ContDiff ℝ ∞ N
  time : ∀ t x y, atTime t x = atTime t y → ∀ n, N x n t = N y n t
  real : ∀ x, reflect (N x) = N (conjugate x)
  translate : ∀ a x, shiftSpectrum a (N x) = N (shift a x)

namespace Law

variable {N M : State h → Spectrum h}

theorem one (h : ℝ) : Law (fun z : State h => z.1) :=
  ⟨contDiff_fst,fun _ _ _ eq n => congrArg (fun z : Launch => z.1 n) eq,fun _ => rfl,fun _ _ => rfl⟩

theorem two (h : ℝ) : Law (fun z : State h => z.2) :=
  ⟨contDiff_snd,fun _ _ _ eq n => congrArg (fun z : Launch => z.2 n) eq,fun _ => rfl,fun _ _ => rfl⟩

theorem add (p : Law N) (q : Law M) : Law (fun z => N z + M z) := by
  refine ⟨p.smooth.add q.smooth,?_,?_,?_⟩
  · intro t x y e n
    exact congrArg₂ (· + ·) (p.time t x y e n) (q.time t x y e n)
  · intro x
    rw [reflect_add,p.real,q.real]
  · intro a x
    rw [shift_add,p.translate,q.translate]

theorem smul (p : Law N) (r : ℝ) : Law (fun z => r • N z) := by
  refine ⟨p.smooth.const_smul r,?_,?_,?_⟩
  · intro t x y e n
    exact congrArg (fun b : ℂ => r • b) (p.time t x y e n)
  · intro x
    rw [reflect_real_smul,p.real]
  · intro a x
    rw [shift_smul,p.translate]

theorem mul (p : Law N) (q : Law M) : Law (fun z => product (N z) (M z)) := by
  have hc : IsBoundedBilinearMap ℝ (fun x : Spectrum h × Spectrum h => product x.1 x.2) :=
    ContinuousLinearMap.isBoundedBilinearMap (𝕜:=ℝ) (E:=Spectrum h) (F:=Spectrum h)
      (G:=Spectrum h) (productCLM h)
  refine ⟨hc.contDiff.comp₂ p.smooth q.smooth,?_,?_,?_⟩
  · intro t x y e n
    rw [Field.product_at,Field.product_at]
    apply tsum_congr
    intro k
    rw [p.time t x y e k,q.time t x y e (n-k)]
  · intro x
    rw [reflect_product,p.real,q.real]
  · intro a x
    rw [shift_product,p.translate,q.translate]

theorem mult (p : Law N) (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (sym : ∀ n, conj (w (-n)) = w n) :
    Law (fun z => multiplier w hw (N z)) := by
  refine ⟨(multiplier_smooth h w hw).comp p.smooth,?_,?_,?_⟩
  · intro t x y e n
    exact congrArg (fun b : ℂ => w n * b) (p.time t x y e n)
  · intro x
    rw [reflect_multiplier w hw sym,p.real]
  · intro a x
    rw [shift_multiplier,p.translate]

theorem join (p : Law N) (q : Law M) : Instant (fun z => (N z,M z)) :=
  fun t x y e => Prod.ext (Subtype.ext (funext (p.time t x y e))) (Subtype.ext (funext (q.time t x y e)))

end Law

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Law.mul
#print axioms MigrationGeometry.RestartDuhamel.Charge.Law.join
