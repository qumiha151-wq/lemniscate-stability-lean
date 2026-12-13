import Migration.ContinuationOrbit
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

/-- At a terminal maximum only the derivative from the left is needed.
The periodic slice attains its global maximum on one compact period. -/
theorem height_barrier {g : ℝ → ℝ → ℝ} {a b P : ℝ} (ab : a ≤ b) (hp : 0 < P)
    (cont : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc 0 P))
    (per : ∀ s ∈ Icc a b, Function.Periodic (g s) P)
    (start : ∀ x, g a x ≤ 0)
    (slope : ∀ s ∈ Ioc a b, ∀ x, (∀ y, g s y ≤ g s x) →
      DifferentiableAt ℝ (fun r => g r x) s ∧ deriv (fun r => g r x) s ≤ 0) :
    ∀ x, g b x ≤ 0 := by
  intro x
  by_contra! pos
  let ε := g b x / (b-a+1)
  have den : 0 < b-a+1 := by linarith
  have ep : 0 < ε := div_pos pos den
  have gap : ε*(b-a+1) = g b x := div_mul_cancel₀ _ den.ne'
  let G := fun z : ℝ × ℝ => g z.1 z.2 - ε*(z.1-a)
  have cg : ContinuousOn G (Icc a b ×ˢ Icc 0 P) :=
    cont.sub (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hb : b ∈ Icc a b := ⟨ab,le_rfl⟩
  have inside : (b,(0:ℝ)) ∈ Icc a b ×ˢ Icc 0 P := ⟨hb,le_rfl,hp.le⟩
  obtain ⟨⟨s,y⟩,⟨hs,_⟩,mx⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(b,0),inside⟩ cg
  have bound (r : ℝ) (hr : r ∈ Icc a b) (u : ℝ) :
      g r u - ε*(r-a) ≤ g s y - ε*(s-a) := by
    obtain ⟨w,hw,e⟩ := (per r hr).exists_mem_Ico₀ hp u
    rw [e]
    exact mx (show (r,w) ∈ Icc a b ×ˢ Icc 0 P from ⟨hr,hw.1,hw.2.le⟩)
  have hs' : a < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro h
    have bnd := bound b hb x
    rw [←h] at bnd
    linarith only [gap,ep,bnd,start y]
  have top (u : ℝ) : g s u ≤ g s y := by linarith only [bound s hs u]
  obtain ⟨diff,nonpos⟩ := slope s ⟨hs',hs.2⟩ y top
  have left := (hasDerivAt_iff_tendsto_slope_left_right.mp diff.hasDerivAt).1
  have low : ε ≤ deriv (fun r => g r y) s := by
    apply ge_of_tendsto left
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs')]
      with r hr h
    have lt : r < s := hr
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr lt)]
    linarith only [bound r ⟨le_of_lt h,lt.le.trans hs.2⟩ y]
  exact ep.not_ge (low.trans nonpos)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.height_barrier
