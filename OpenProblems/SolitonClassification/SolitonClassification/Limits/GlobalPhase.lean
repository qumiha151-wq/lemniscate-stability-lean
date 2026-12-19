import SolitonClassification.Limits.StressPhase
import SolitonClassification.Limits.ArcCorrector

/-! # A single phase lift along the entire positive-stress curve -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


theorem global_clock (i : ∀ t, 0<z.w t) : Continuous z.clock := by
  have d : Continuous z.m :=
    continuous_iff_continuousAt.mpr fun t => (z.m_d (i t)).continuousAt
  exact ((z.r_c.const_mul _).div_const _).sub
    ((d.mul z.F_c).div (z.w_c.const_mul _) fun t => mul_ne_zero two_ne_zero (i t).ne')

theorem global_phase (i : ∀ t, 0<z.w t) :
    ∃ g : ℝ → ℝ, (∀ s, HasDerivAt g (z.clock s) s) ∧
      (∀ s, M (g s)=z.m s) ∧ (∀ s, V (g s)=z.v s) := by
  obtain ⟨u,k,l⟩ := point_on_oval (z.normalized (i 0))
  let g s := cumulative z.clock s+u
  have d (s : ℝ) : HasDerivAt g (z.clock s) s := (cumulative_d (z.global_clock i) s).add_const u
  let p := fun t => (M (g t),V (g t))
  let q := fun t => (z.m t,z.v t)
  have h (t : ℝ) : p t=q t := by
    have a : 0∈Ioo (-|t|-1) (|t|+1) := ⟨by linarith [abs_nonneg t],by linarith [abs_nonneg t]⟩
    have b : t∈Icc (-|t|-1) (|t|+1) :=
      ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
    exact clock_unique (p:=p) (q:=q) a (z.global_clock i).continuousOn
      (fun s _ => ((M_d (g s)).comp s (d s)).prodMk ((V_d (g s)).comp s (d s)))
      (fun s _ => (z.m_d (i s)).prodMk (z.v_d (i s)))
      (by simp [p,q,g,cumulative,k,l]) b
  exact ⟨g,d,fun t => (Prod.mk.inj (h t)).1,fun t => (Prod.mk.inj (h t)).2⟩

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.global_phase
