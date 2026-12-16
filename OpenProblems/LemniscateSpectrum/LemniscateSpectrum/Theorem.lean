import LemniscateSpectrum.Variation
import LemniscateSpectrum.Algebraic

/-! The spectral theorem for the standard Bernoulli lemniscate. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

namespace Bernoulli

/-- Algebraic simplicity, specified without any convention for the
algebraic multiplicity of an unbounded operator. -/
def SimpleRotation (m : ℕ) : Prop :=
  profile.cell.Eigen 0 (profile.rotation m) ∧
  (∀ f : Cover P m, profile.cell.Operator f 0 ↔ ∃ a : ℂ, f = a • profile.rotation m) ∧
  ∀ f g : Cover P m, profile.cell.Operator f 0 → profile.cell.Operator g f → f = 0

theorem simple {m : ℕ} (h : 0 < m) : SimpleRotation m :=
  ⟨profile.rotation_eigen h,profile.nullspace h,profile.semisimple h⟩

theorem physical_rotation (m : ℕ) :
    ⇑(profile.rotation m) =ᵐ[Periodic.measure (length P m)]
    (fun x => Complex.ofReal (-d*(X x*T x + Y x*S x))) :=
  (profile.rotation_ae m).trans (Eventually.of_forall rotation)

theorem periodic_H4 {m : ℕ} (hm : 0 < m) (f g : Cover P m) :
    profile.cell.Operator f g ↔
    ∃ U H, Cell.H4 f H U ∧ ⇑g =ᵐ[Periodic.measure (length P m)] profile.cell.action U H :=
  Cell.realization (mul_pos (Nat.cast_pos.mpr (by omega : 0 < 2*m)) pos)

/-- The spectrum in the indicated half-plane consists only of
real, semisimple eigenvalues. -/
theorem real_edge {m : ℕ} (h : 0 < m) {w : ℂ} (hw : -(1/4) < w.re)
    (e : w ∈ profile.cell.spectrum (length P m)) :
    ↑w.re = w ∧ (∃ f : Cover P m, profile.cell.Eigen w f) ∧
    ∀ f g : Cover P m, profile.cell.Eigen w f → ¬ profile.cell.Operator g (f+w • g) := by
  have b : 0 < 2*m := by omega
  obtain ⟨z,_,r⟩ := (profile.cell.floquet w b).mp ((profile.cell.spectrum_iff b w).mp e)
  exact ⟨((profile.cell.root_iff z.norm_coe (by linarith : -(7/2) < w.re)).mpr r).real z.norm_coe hw,
    (profile.cell.spectrum_point b w).mp e,fun _ g a => a.no_chain b hw g⟩

/-- Quantitative spectral theorem for the explicit Bernoulli curve.
The constant is independent of the cover. The sharp coefficient is
a quotient of single-cell boundary data, without a numerical oracle. -/
theorem spectral_stability :
    (∀ m : ℕ, 0 < m → SimpleRotation m) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → c/(m:ℝ)^2 ≤ profile.spectralGap m) ∧
    0 < profile.diffusion ∧
    Tendsto (fun m : ℕ => (m:ℝ)^2 * profile.spectralGap m) atTop (𝓝 (π^2 * profile.diffusion)) ∧
    (∀ᶠ m : ℕ in atTop, IsGreatest (profile.spectralRates m) (profile.band (Cyclic.first m)) ∧
      profile.spectralGap m = profile.factor (Cyclic.first m) * (2*sin (π/(2*m)))^2) :=
  ⟨fun _ => simple,profile.spectral_lower,profile.diffusion_pos,profile.spectral_limit,
    profile.spectral_maximum⟩

theorem uniform_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∀ w ∈ profile.cell.spectrum (length P m),
      w ≠ 0 → w.re ≤ - (c/(m:ℝ)^2) := profile.spectral_bound

end Bernoulli

end

end LemniscateSpectrum

#print axioms LemniscateSpectrum.Bernoulli.periodic_H4
#print axioms LemniscateSpectrum.Bernoulli.physical_rotation
#print axioms LemniscateSpectrum.Bernoulli.simple
#print axioms LemniscateSpectrum.Bernoulli.real_edge
#print axioms LemniscateSpectrum.Bernoulli.spectral_stability
#print axioms LemniscateSpectrum.Bernoulli.uniform_bound
