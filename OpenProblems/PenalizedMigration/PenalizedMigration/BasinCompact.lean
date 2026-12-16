import PenalizedMigration.BasinJetRead

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow
namespace Four

theorem small_on_circle {E : Type} [NormedAddCommGroup E] {F : E × ℝ → ℝ}
    (c : ∀ x, ContinuousAt F (0,x)) (zero : ∀ x, F (0,x) = 0)
    {a : ℝ} (pos : 0<a) :
    ∃ d : ℝ, 0<d ∧ ∀ v : E, ‖v‖ < d → ∀ x ∈ Icc 0 period, |F (v,x)| < a := by
  let W := {z : E × ℝ | |F z| < a}
  have sub : ({0} : Set E) ×ˢ Icc (0:ℝ) period ⊆ interior W := by
    rintro ⟨v,x⟩ ⟨hv,_⟩
    have e : v = 0 := hv
    subst v
    have h : |F (0,x)| < a := by simpa only [zero,abs_zero] using pos
    exact mem_interior_iff_mem_nhds.mpr ((c x).abs.eventually (Iio_mem_nhds h))
  obtain ⟨U,V,oU,_,inu,inv,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  obtain ⟨d,dd,bd⟩ := Metric.mem_nhds_iff.mp (oU.mem_nhds (inu (mem_singleton 0)))
  refine ⟨d,dd,?_⟩
  intro v hv x hx
  have b : v ∈ U := bd (by rwa [Metric.mem_ball,dist_zero_right])
  change (v,x) ∈ W
  exact interior_subset (inc (show (v,x) ∈ U ×ˢ V from ⟨b,inv hx⟩))

abbrev Increment := ℝ × ℝ × Fourth

/-- Errors in length scale, arclength up to this label, and the four
derivatives at this label. The inverse arclength map never has to be
differentiated with respect to the perturbed curve. -/
def error (γ : ℝ → ℂ) (r : ℝ) (p : Increment × ℝ) :=
  (r+p.1.1)^3 * high (read γ p.2 + p.1.2.2) -
    curvatureJet γ r ((r*p.2+p.1.2.1)/(r+p.1.1))

variable {γ : ℝ → ℂ} {r : ℝ} {f : ℝ → ℝ}

theorem error_cont (c : Chart γ r f) (x : ℝ) : ContinuousAt (error γ r) (0,x) := by
  have p := c.loop
  have s : Continuous (curvatureJet γ r) :=
    continuous_const.mul (curvatureSecond_smooth p.smooth p.regular).continuous
  let z := ((0:Increment),x)
  have v : Continuous (fun q : Increment × ℝ => read γ q.2 + q.1.2.2) :=
    ((read_smooth p.smooth).continuous.comp continuous_snd).add continuous_fst.snd.snd
  have ok : (read γ z.2 + z.1.2.2).1.1.1 ≠ 0 := by
    change (read γ x + 0).1.1.1 ≠ 0
    rw [add_zero]
    exact p.regular x
  have high_cont : ContinuousAt (fun q : Increment × ℝ =>
      high (read γ q.2 + q.1.2.2)) z :=
    (smooth_high (p:=read γ z.2 + z.1.2.2) ok).continuousAt.comp
      (f:=fun q : Increment × ℝ => read γ q.2 + q.1.2.2) (v.continuousAt (x:=z))
  have R : Continuous (fun q : Increment × ℝ => r + q.1.1) :=
    continuous_const.add continuous_fst.fst
  have R0 : r+z.1.1 ≠ 0 := by simpa [z] using c.1.ne'
  have u : ContinuousAt (fun q : Increment × ℝ => (r*q.2+q.1.2.1)/(r+q.1.1)) z :=
    ((continuous_const.mul continuous_snd).add continuous_fst.snd.fst).continuousAt.div
      R.continuousAt R0
  exact ((R.continuousAt.pow 3).mul high_cont).sub (s.continuousAt.comp u)

theorem error_zero (c : Chart γ r f) (x : ℝ) : error γ r (0,x) = 0 := by
  change (r+0)^3 * high (read γ x + 0) - curvatureJet γ r ((r*x+0)/(r+0)) = 0
  rw [add_zero,add_zero,add_zero,mul_div_cancel_left₀ _ c.1.ne',
    ←recover c.loop,curvatureJet,sub_self]

end Four

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.small_on_circle
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.error_cont
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.error_zero
