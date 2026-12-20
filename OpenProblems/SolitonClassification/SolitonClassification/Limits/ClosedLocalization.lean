import SolitonClassification.Limits.ClosedAlternatives

/-! # The first axis localization theorem for a full closed immersion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem full_turn (p : Profile) : p.totalTurn p.length=p.rotation := by
  rw [Profile.totalTurn,Profile.length,mul_div_cancel₀ _ p.Ap.ne'];rfl

theorem closed_return (p : Profile) : HalfReturn p p.length := by
  have t : p.T p.c.period=spin p.rotation*p.T 0 :=
    p.c.lowBendingCurve.tangent_eq_exp_integral_curvature (0:ℝ) p.c.period
  have a : p.T p.c.period=p.T 0 := by
    have i := p.c.periodic_tx 0
    have j := p.c.periodic_ty 0
    rw [zero_add] at i j
    simp only [Profile.T,ClosedUnitFrenetCurve.lowBendingCurve,i,j]
  have ne : p.T 0≠0 := norm_ne_zero_iff.mp
    ((p.c.lowBendingCurve.tangent_unit 0).trans_ne one_ne_zero)
  have b := mul_right_cancel₀ ne (t.symm.trans (a.trans (one_mul _).symm))
  obtain ⟨k,h⟩ := spin_integral.mp b
  exact ⟨2*k,by rw [full_turn,h];push_cast;ring⟩

theorem closed_localization {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress →
      (p.length≤B ∨ |p.rotation|≤B) →
      |p.minimumStress-1|<ε ∨ |p.minimumStress-target^2|<ε := by
  obtain ⟨R,h⟩ := alternatives d i B
  exact ⟨R,fun p a b c => h p a p.length ⟨b,p.lap,by rw [full_turn];exact c⟩ (closed_return p)⟩

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.full_turn
#print axioms ClosedSimilarity.Limits.Selected.closed_return
#print axioms ClosedSimilarity.Limits.Selected.closed_localization
