import Migration.LocalJet
import Migration.LocalDirection
import Migration.LocalComparison

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace LocalRate


open AngularPiece

/-- All tests use finite coefficients.  The direction trial may be
complex and need not have any symmetry or constant modulus. -/
structure Check (S : ℝ) (F : Series) (b : Twin) (q V W : Series) : Prop where
  tail : Truncation S F q
  tangent : TangentTest q W
  rounding : sizeS (diffS (velocityS S q) V) ≤ tol
  cap : sizeS V ≤ 1
  polys : Polys (coeffH S q) V W b

variable {S : ℝ} {F q V W : Series} {b : Twin}

theorem Check.at_point (c : Check S F b q V W) (hs : 0 < S)
    {y : ℝ} (hy : |y| ≤ 1) {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (hf : ∀ x, f x = realVal F y x + Real.pi) :
    |S * logRate f + b.E.slope ((1+y)/2)| ≤ 1/50000 ∧
    S * ((centerRate f).im + logRate f * b.B.eval ((1+y)/2)) ≤ b.B.slope ((1+y)/2) := by
  have k := val_primitive (coeffH S q) y
  have e := approximation (q:=realVal q y) (W:=val W y)
    (K:=realVal (prim (coeffH S q)) y) (V:=realVal V y)
    (c.tail.approx hy hf) hs sf (real_cont (coeffH S q) y) (stress_eq S q y)
    k.1 (fun x _ => k.2 x) (real_cont V y)
    (fun x _ => round_velocity c.rounding hy x) (fun x _ => (real_bound V hy x).trans c.cap)
    (fun x => (real_dx q y x).differentiableAt) (fun x => (val_dx W y x).differentiableAt)
    (c.tangent.start hy) (fun x _ => c.tangent.err hy x) (fun x _ => c.tail.phase hy hf x)
  obtain ⟨a,d,m⟩ := c.polys.bounds hy
  rw [mul_add,← mul_assoc]
  exact pass_point e.1 e.2 a d m

/-- No subdivision or sampling of the unit interval is used. -/
theorem Check.pass {p : AngularPiece} (c : Check p.S F b q V W)
    (hf : ∀ s x, p.f s x = realVal F (1-2*s/p.S) x + Real.pi) :
    p.Pass b := by
  have test (s : ℝ) (hs : s ∈ Icc 0 p.S) :
      |p.S * logRate (p.f s) + b.E.slope (1-s/p.S)| ≤ 1/50000 ∧
      p.S * ((centerRate (p.f s)).im + logRate (p.f s) * b.B.eval (1-s/p.S))
        ≤ b.B.slope (1-s/p.S) := by
    have hy : |1-2*s/p.S| ≤ 1 := by
      have k : 2*s/p.S ≤ 2 := (div_le_iff₀ p.size).mpr (by linarith [hs.2])
      have v : 0 ≤ 2*s/p.S := div_nonneg (by linarith [hs.1]) p.size.le
      rw [abs_le]
      constructor <;> linarith
    have sf : ContDiff ℝ ∞ (p.f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
    have t := c.at_point p.size hy sf (hf s)
    rwa [show (1+(1-2*s/p.S))/2 = 1-s/p.S by ring] at t
  exact ⟨fun s hs => (test s hs).1,fun s hs => (test s (Ioo_subset_Icc_self hs)).2⟩

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Check.at_point
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Check.pass
