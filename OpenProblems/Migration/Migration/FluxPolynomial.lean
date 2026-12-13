import Migration.FluxInput
import Migration.FluxStress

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


def phaseS (F : Series) : Series :=
  let v := reS (dx F)
  let w := reS (dx (dx F))
  let top := reS (dx (dx (dx (dx F))))
  diffS (prodS v (reS (prim (coeffH 1 F))))
    (top ++ times (prodS (sqS v) w) (5/2))

/-- Exact normalized residual. Its total degree in the angle data
is at most five. No exponential of the angle is needed here. -/
def loadS (S : ℝ) (F : Series) : Series :=
  diffS (times (phaseS F) S) (times (reS (dy F)) 2)

variable {F : Series} {y : ℝ} {f : ℝ → ℝ}

theorem jet_eq (hf : ∀ x, f x = realVal F y x + Real.pi) (n : ℕ) :
    iteratedDeriv (n+1) f = realVal (dx^[n] (dx F)) y := by
  induction n with
  | zero =>
    rw [iteratedDeriv_one,funext hf]
    exact funext fun x => ((real_dx F y x).add_const Real.pi).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun x => (real_dx _ y x).deriv

theorem phase_eq (sf : ContDiff ℝ ∞ f) (hf : ∀ x, f x = realVal F y x + Real.pi)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    val (phaseS F) y x = (phaseRate f x:ℂ) := by
  have j : iteratedDeriv 4 f = realVal (dx (dx (dx (dx F)))) y := jet_eq hf 3
  have w : iteratedDeriv 2 f = realVal (dx (dx F)) y := jet_eq hf 1
  have v : iteratedDeriv 1 f = realVal (dx F) y := jet_eq hf 0
  rw [phaseRate,j,v,w,← prim_exact F y sf hf x hx]
  simp only [phaseS,sqS,val_diffS,val_append,val_times,val_prodS,val_reS,realVal]
  push_cast
  ring

theorem time_eq {S : ℝ} {u : ℝ → ℝ → ℝ}
    (hf : ∀ s x, u s x = realVal F (1-2*s/S) x + Real.pi) (s x : ℝ) :
    deriv (fun t => u t x) s = realVal (dy F) (1-2*s/S) x * (-(2/S)) := by
  have h : HasDerivAt (fun y => realVal F y x) (realVal (dy F) (1-2*s/S) x) (1-2*s/S) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (val_dy F _ x)
  have a : HasDerivAt (fun t => 1-2*t/S) (-(2/S)) s := by
    simpa only [mul_one] using ((((hasDerivAt_id' s).const_mul 2).div_const S).const_sub 1)
  simp_rw [hf]
  exact ((h.comp s a).add_const Real.pi).deriv

theorem load_eq {p : AngularPiece}
    (hf : ∀ s x, p.f s x = realVal F (1-2*s/p.S) x + Real.pi)
    (s x : ℝ) (hx : x ∈ Icc 0 period) :
    realVal (loadS p.S F) (1-2*s/p.S) x = p.S * p.defectAngle s x := by
  have sf : ContDiff ℝ ∞ (p.f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
  rw [realVal,loadS,val_diffS,val_times,val_times,val_reS,phase_eq sf (hf s) x hx,
    AngularPiece.defectAngle,time_eq hf]
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,realVal]
  field_simp [p.size.ne']
  ring

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.jet_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.phase_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.time_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.load_eq
