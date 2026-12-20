import SolitonClassification.Limits.OrientationPair

/-! # A common envelope for the slow coordinates, depending only on the stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

structure Envelope (p : Circuit) (L : ℝ) : Prop where
  large : 1≤L
  w : ∀ t, (p.slow.w t)⁻¹ ≤ L
  x : ∀ o t, |X p o t|≤L
  y : ∀ t, |Y p t|≤L
  e : ∀ o t, |energy p o t|≤L

theorem common_envelope {δ : ℝ} (d : 0<δ) :
    ∃ L, 1≤L ∧ ∀ p : Circuit, δ≤p.minimumStress → Envelope p L := by
  have c := Circuit.universal_large
  let K := 2*Circuit.universal/√δ
  let L := max (max 1 δ⁻¹) (max K (K^2+K^2+3))
  have b : max 1 δ⁻¹ ≤ L := le_max_left _ _
  have v : max K (K^2+K^2+3)≤L := le_max_right _ _
  have i := (le_max_left _ _).trans b
  have l := (le_max_left _ _).trans v
  refine ⟨L,i,fun p h => ?_⟩
  obtain ⟨_,_,_,e⟩ := p.least_stress
  have t (u : ℝ) := h.trans (e u)
  have w (u : ℝ) := d.trans_le (t u)
  have m (u : ℝ) : √δ≤s p u := Real.sqrt_le_sqrt (t u)
  have x (o : Bool) (u : ℝ) : |X p o u|≤K := by
    rw [X,abs_div,abs_mul,sign_abs,one_mul,abs_of_nonneg (show 0≤s p u from Real.sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) (p.load_bounds (w u)).1 (by positivity) (m u)
  have y (u : ℝ) : |Y p u|≤K := by
    rw [Y,abs_div,abs_of_nonneg (show 0≤s p u from Real.sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) (p.load_bounds (w u)).2 (by positivity) (m u)
  refine ⟨i,fun u => ?_,
    fun o u => (x o u).trans l,fun u => (y u).trans l,fun o u => ?_⟩
  · apply le_trans _ ((le_max_right _ _).trans b)
    simpa only [one_div] using one_div_le_one_div_of_le d (t u)
  apply le_trans _ ((le_max_right _ _).trans v)
  have a := p.ap
  have z := γ_pos
  have j := mul_le_mul_of_nonneg_left gamma_lt_one.le a.le
  rw [energy,abs_of_nonneg (by positivity)]
  have x2 := sq_le_sq.mpr ((x o u).trans (le_abs_self _))
  have y2 := sq_le_sq.mpr ((y u).trans (le_abs_self _))
  linarith only [x2,y2,j,p.a_le]

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.common_envelope
