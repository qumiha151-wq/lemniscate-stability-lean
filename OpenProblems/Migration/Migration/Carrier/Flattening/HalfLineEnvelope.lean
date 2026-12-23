import Migration.Carrier.CellFourier.PhysicalProduct
import Migration.Carrier.Frequency.Multiplier
import Migration.ContinuationSpectrum
import Migration.Carrier.AffineCell.EternalAngle

/-! # One summable Fourier majorant on the whole time half-line -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  Frequency AffineCell
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

/-- Both Fourier normalizations use the same oriented circle. -/
theorem circle_coeff (w : ℝ → ℂ) (n : ℤ) :
    coeff w n = cf 0 w n := by
  rw [coeff,fourierCoeffOn_eq_integral,sub_zero,Complex.real_smul]
  simp only [fourier_neg,mode_fourier,smul_eq_mul,cf,avg,period]

def liftR (f : ℝ → ℝ) (x : ℝ) : ℂ := f x
def amp (f : ℝ → ℝ) (n : ℤ) := ‖cf 0 (liftR f) n‖

theorem lifted (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) :
    SmoothCell (liftR f) :=
  ⟨fun x => congrArg Complex.ofReal (p x),Complex.ofRealCLM.contDiff.comp c⟩

theorem amp_d (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) (n : ℤ) :
    amp (deriv f) n = |(n:ℝ)| * amp f n := by
  have l := lifted c p
  have m : SmoothCell (liftR (deriv f)) := by
    simpa only [iteratedDeriv_one] using lifted (smooth_all_jets c 1) (periodic_jet p 1)
  have e := cf_deriv (cyclic_zero.mpr l.cyc)
    (g:=liftR (deriv f)) (fun x => ((c.differentiable (by simp)) x).hasDerivAt.ofReal_comp)
    m.smooth.continuous n
  rw [amp,e,norm_mul,norm_mul,Complex.norm_I,mul_one,symbol,add_zero,
    Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem amp_jet (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) (j : ℕ) (n : ℤ) :
    amp (iteratedDeriv j f) n = |(n:ℝ)|^j * amp f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,amp_d (smooth_all_jets c j) (periodic_jet p j),ih,pow_succ']
    ring

/-- A single summable majorant works on the full time half-line. -/
structure Envelope (u : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (u t)
  cycle : ∀ t, Function.Periodic (u t) period
  bound : ∃ M : ℤ → ℝ, Summable M ∧ ∀ t ≥ 0, ∀ n, amp (u t) n ≤ M n

namespace Envelope
variable (h : Envelope u) (g : Envelope v)
include h

theorem cell (t : ℝ) : SmoothCell (liftR (u t)) := lifted (h.smooth t) (h.cycle t)

theorem uniform : ∃ C, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, ‖u t x‖ ≤ C := by
  obtain ⟨M,l,d⟩ := h.bound
  refine ⟨∑' n, M n,tsum_nonneg (fun n => (norm_nonneg _).trans (d 0 le_rfl n)),?_⟩
  intro t i x
  have k := h.cell t
  have e := synthesize k.cyc k.smooth.continuous k.fast.summable_norm.of_norm x
  rw [← Complex.norm_real]
  apply e.norm_le_of_bounded l.hasSum
  intro n
  rw [norm_mul,mode_norm, mul_one]
  exact d _ i _

include g
theorem add : Envelope (fun t x => u t x + v t x) := by
  obtain ⟨M,l,d⟩ := h.bound
  obtain ⟨L,o,e⟩ := g.bound
  refine ⟨fun t => (h.smooth t).add (g.smooth t),fun t => (h.cycle t).add (g.cycle t),
    M+L,l.add o,fun t i n => ?_⟩
  have r : liftR (fun x => u t x + v t x) = fun x => liftR (u t) x + liftR (v t) x :=
    funext fun _ => Complex.ofReal_add ..
  rw [amp,r,cf_add _ _ (h.cell t).smooth.continuous (g.cell t).smooth.continuous]
  exact (norm_add_le ..).trans (add_le_add (d t i n) (e t i n))

theorem mul : Envelope (fun t x => u t x * v t x) := by
  obtain ⟨M,l,d⟩ := h.bound
  obtain ⟨L,o,e⟩ := g.bound
  have m : 0 ≤ M := fun n => (norm_nonneg _).trans (d 0 le_rfl n)
  have p : 0 ≤ L := fun n => (norm_nonneg _).trans (e 0 le_rfl n)
  have a : Summable (fun z : ℤ × ℤ => M z.2 * L (z.1-z.2)) :=
    CellFourier.split.summable_iff.mpr (l.mul_of_nonneg o m p)
  refine ⟨fun t => (h.smooth t).mul (g.smooth t),fun t => (h.cycle t).mul (g.cycle t),
    _,a.prod,fun t i n => ?_⟩
  have r : liftR (fun x => u t x * v t x) = fun x => liftR (u t) x * liftR (v t) x :=
    funext fun _ => Complex.ofReal_mul ..
  rw [amp,r]
  apply ((h.cell t).product (g.cell t).smooth.continuous 0 n).norm_le_of_bounded
    (a.prod_factor n).hasSum
  intro k
  rw [norm_mul]
  exact mul_le_mul (d t i k) (e t i _) (norm_nonneg _) (m _)

end Envelope

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.circle_coeff
#print axioms MigrationGeometry.Carrier.Flattening.amp_jet
#print axioms MigrationGeometry.Carrier.Flattening.Envelope.uniform
#print axioms MigrationGeometry.Carrier.Flattening.Envelope.mul
