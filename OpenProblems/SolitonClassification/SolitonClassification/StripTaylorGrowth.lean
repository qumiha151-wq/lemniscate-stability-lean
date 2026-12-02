import SolitonClassification.StripTaylorRadius
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
open Complex Set Filter Metric
open scoped Topology ENNReal NNReal
namespace ClosedSimilarity.CurvatureStrip

/-- Real-valued Cauchy–Hadamard growth for the actual signed curvature
derivatives, with the same real expansion center as the boundary obstruction. -/
theorem real_taylor_growth {k:ℝ→ℝ} {t H:ℝ} (hp:0<H)
    (rad:(realTaylorSeries k t).radius=ENNReal.ofReal H) :
    limsup (fun n:ℕ=>|iteratedDeriv n k t/(n.factorial:ℝ)|^(1/(n:ℝ))) atTop=H⁻¹ := by
  let P:=realTaylorSeries k t
  let a (n:ℕ) : ℝ≥0∞:=↑(‖P n‖₊ ^ (1/(n:ℝ)) : ℝ≥0)
  have hr : limsup a atTop=(ENNReal.ofReal H)⁻¹ := P.radius_inv_eq_limsup.symm.trans (congrArg Inv.inv rad)
  have finite : limsup a atTop<∞ := by rw [hr];simp [hp]
  obtain ⟨b,hb,_⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp finite
  have bounded : ∀ᶠ n in atTop,a n≤(b:ℝ≥0∞) := (eventually_lt_of_limsup_lt hb).mono (fun _ h=>h.le)
  have conv := ENNReal.limsup_toReal_eq (by simp : (b:ℝ≥0∞)≠∞) bounded
  have val (n:ℕ) : (a n).toReal=|iteratedDeriv n k t/(n.factorial:ℝ)|^(1/(n:ℝ)) := by
    simp only [a,ENNReal.coe_toReal,NNReal.coe_rpow,coe_nnnorm,P.norm_apply_eq_norm_coef]
    rw [show P.coeff n=((iteratedDeriv n k t:ℝ):ℂ)/(n.factorial:ℂ) from
      FormalMultilinearSeries.coeff_ofScalars]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [val] at conv
  rw [hr,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le] at conv
  exact conv

theorem LocatedBoundary.exists_taylor_radius_and_growth {k:ℝ→ℝ} {L C:ℝ} (bd:LocatedBoundary k L C) :
    ∃(H t:ℝ)(f:ℂ→ℂ),H=sSup (widths k) ∧ 0<H ∧ H<C ∧ t∈Icc 0 L ∧ Represents k H f ∧
      (∀z:ℂ,z=⟨t,H⟩ ∨ z=⟨t,-H⟩ →
        ¬∃g:ℂ→ℂ,MeromorphicAt g z ∧ g=ᶠ[𝓝[strip H] z] f) ∧
      (realTaylorSeries k t).radius=ENNReal.ofReal H ∧
      limsup (fun n:ℕ=>|iteratedDeriv n k t/(n.factorial:ℝ)|^(1/(n:ℝ))) atTop=H⁻¹ := by
  obtain ⟨H,t,f,eq,hp,hc,ht,r,hol,bad⟩:=bd
  have rad:=taylor_radius_at_obstruction hp r hol t (bad _ (Or.inl rfl))
  exact ⟨H,t,f,eq,hp,hc,ht,r,bad,rad,real_taylor_growth hp rad⟩

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.LocatedBoundary.exists_taylor_radius_and_growth
