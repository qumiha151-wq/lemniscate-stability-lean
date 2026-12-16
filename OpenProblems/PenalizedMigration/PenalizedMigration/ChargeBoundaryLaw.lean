import PenalizedMigration.ChargeMotion

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

open Flow
variable {T lam : ℝ} {X : ℝ → ℝ → ℂ}

private abbrev strip (T : ℝ) := Icc 0 T ×ˢ (univ:Set ℝ)

private theorem spatial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : 0<T) {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (strip T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => deriv (f z.1) z.2) (strip T) := by
  have uq : UniqueDiffOn ℝ (strip T) := (uniqueDiffOn_Icc hp).prod uniqueDiffOn_univ
  have q : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (Function.uncurry f) (strip T) z (0,1))
      (strip T) := (hf.fderivWithin uq (by simp)).clm_apply contDiffOn_const
  apply q.congr
  intro z hz
  have d := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have path : HasDerivAt (fun y : ℝ => (z.1,y)) (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have into : ∀ᶠ y : ℝ in 𝓝 z.2, (z.1,y) ∈ strip T :=
    Eventually.of_forall fun y => ⟨hz.1,mem_univ y⟩
  exact (d.comp_hasDerivAt_of_eq z.2 path into rfl).deriv

private theorem strip_law (g : ℝ → ℝ → ℂ)
    (hp : 0<T) (hc : ContinuousOn (Function.uncurry X) (strip T))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (strip T))
    (d : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => X u x) (g s x) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => X s x) (g t x) (Icc 0 T) t := by
  have path : ContinuousOn (fun t : ℝ => (t,x)) (Icc 0 T) :=
    continuousOn_id.prodMk continuousOn_const
  have into : MapsTo (fun t : ℝ => (t,x)) (Icc 0 T) (strip T) :=
    fun _ hs => ⟨hs,mem_univ _⟩
  exact time_boundary (f:=fun s => X s x) (g:=fun s => g s x) hp
    (hc.comp path into) (hg.continuousOn.comp path into) (fun s hs => d s hs x) ht

namespace Physical
variable (p : Physical T lam X)
include p

private theorem metric : ContDiffOn ℝ ∞
    (fun z : ℝ × ℝ => speed (X z.1) z.2) (strip T) :=
  (spatial_smooth p.pos p.smooth).norm ℝ (fun z hz => (p.slices _ hz.1).2.2 z.2)

private theorem arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (strip T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => arcDerivative (X z.1) (f z.1) z.2) (strip T) :=
  (p.metric.inv (fun z hz => (speed_pos (p.slices _ hz.1).2.2 z.2).ne')).smul
    (spatial_smooth p.pos hf)

private theorem bend :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => curvature (X z.1) z.2) (strip T) := by
  have t := p.arc p.smooth
  have num := Complex.imCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.contDiff.comp_contDiffOn t).mul
      (spatial_smooth p.pos (f:=fun s => tangent (X s)) t))
  exact num.div p.metric (fun z hz => (speed_pos (p.slices _ hz.1).2.2 z.2).ne')

theorem velocity :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ =>
      -(force (X z.1) z.2 - lam*curvature (X z.1) z.2) • normal (X z.1) z.2) (strip T) := by
  have k := p.bend
  have a := p.arc (f:=fun s => curvature (X s)) k
  have b := p.arc (f:=fun s => curvatureGradient (X s)) a
  have f : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => force (X z.1) z.2) (strip T) :=
    b.add ((k.pow 3).div_const 2)
  exact (f.sub (contDiffOn_const.mul k)).neg.smul (contDiffOn_const.mul (p.arc p.smooth))

/-- The one-sided equation at launch and at the final included time. -/
theorem law_closed {t : ℝ} (ht : t∈Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => X s x)
      (-(force (X t) x - lam*curvature (X t) x) • normal (X t) x) (Icc 0 T) t :=
  strip_law (X:=X) (fun s u => -(force (X s) u - lam*curvature (X s) u) • normal (X s) u)
    p.pos p.cont p.velocity p.law ht x

end Physical

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Physical.velocity
#print axioms MigrationGeometry.RestartDuhamel.Charge.Physical.law_closed
