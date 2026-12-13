import Migration.VariationGlobal
import Migration.VariationImmersion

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

open GeometricRate

theorem at_member {X : ℝ → ℝ → ℝ → ℂ}
    (sm : ContDiffOn ℝ ∞ (positionFamily X) (region (Ioi 0))) (s : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (X s)) ((Ioi 0 : Set ℝ) ×ˢ univ) :=
  sm.comp ((contDiffOn_const (c:=s)).prodMk contDiffOn_id) (fun _ hz => ⟨mem_univ _,hz⟩)

theorem single_smooth {γ : ℝ → ℂ} {r : ℝ} {f : ℝ → ℝ} {X : ℝ → ℝ → ℂ}
    (pg : Function.Periodic γ period) (hr : 0<r) (pf : Function.Periodic f period)
    (sf : ContDiff ℝ ∞ f) (vel : ∀ s, HasDerivAt γ ((r:ℂ)*direction (f s)) s)
    (rep : ∀ {H : ℝ} {θ : ℝ → ℝ → ℝ}, 0 < H → PhasePath H θ → θ 0 = f →
      ∀ u ∈ Icc 0 H, X (runTime r θ u) = nativeX (γ 0) r θ u) :
    ContDiffOn ℝ ∞ (Function.uncurry X) ((Ioi 0 : Set ℝ) ×ˢ univ) :=
  at_member (smooth_of_representation (γ:=fun _ => γ) (r:=fun _ => r)
    (f:=fun _ => f) (X:=fun _ => X) (sf.comp contDiff_snd) contDiff_const contDiff_const
    (fun _ => hr) (fun _ => pf) (fun _ => pg) (fun _ => vel) (fun _ => rep)) 0

theorem smooth_before_label {X : ℝ → ℝ → ℂ} {L : ℝ → ℝ}
    (onto : Function.Surjective L) (sl : ContDiff ℝ ∞ L) (pos : ∀ s, 0 < deriv L s)
    (sm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => X z.1 (L z.2)) ((Ioi 0 : Set ℝ) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry X) ((Ioi 0 : Set ℝ) ×ˢ univ) := by
  let E := ((strictMono_of_deriv_pos pos).orderIsoOfSurjective L onto).toHomeomorph
  let q : ℝ → ℝ := E.symm
  have dq : ContDiff ℝ ∞ q := E.contDiff_symm_deriv (fun s => (pos s).ne')
    (fun s => (sl.differentiable (by simp) s).hasDerivAt) sl
  have inv (u : ℝ) : L (q u) = u := E.apply_symm_apply u
  have a : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1,q z.2)) :=
    contDiff_fst.prodMk (dq.comp contDiff_snd)
  exact (sm.comp a.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)).congr
    (fun z _ => congrArg (X z.1) (inv z.2).symm)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.single_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.smooth_before_label
