import SolitonClassification.NashAllTurnsRigidity
import SolitonClassification.LowBendingCircles

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (c : ClosedUnitFrenetCurve)

/-- Both normalized-bending sublevels give an explicit once-covered circle in
the original coordinates, for an arbitrary similarity centre. -/
theorem nash_only_singly_covered_circles (a b x₀ y₀ : ℝ)
    (shape : ∀s, c.positionForce s=
      -a*(-(c.x s-x₀)*c.ty s+(c.y s-y₀)*c.tx s)-
       b*((c.x s-x₀)*c.tx s+(c.y s-y₀)*c.ty s))
    (cap : c.period*(∫s in 0..c.period,c.k s^2)<Real.pi^4 ∨
      (((∫s in 0..c.period,c.k s)=2*Real.pi ∨ (∫s in 0..c.period,c.k s)= -(2*Real.pi)) ∧
        c.period*(∫s in 0..c.period,c.k s^2)≤(57069/5000)*Real.pi^2)) :
    ∃ (K : ℝ) (O A : ℂ), (K*c.period=2*Real.pi ∨ K*c.period= -(2*Real.pi)) ∧
      A≠0 ∧ ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*Complex.I=O+A*Complex.exp (((K*s:ℝ):ℂ)*Complex.I) := by
  let g := c.lowBendingRecenter x₀ y₀
  have law (s : ℝ) : g.force s= -a*g.normalSupport s-b*g.tangentSupport s := by
    have hs := shape s
    rw [c.positionForce_eq] at hs
    exact hs
  obtain ⟨K,tr,hk⟩ : ∃K:ℝ,(K*g.period=2*Real.pi ∨ K*g.period= -(2*Real.pi)) ∧ ∀s,g.k s=K := by
    rcases cap with small|⟨turns,middle⟩
    · exact g.nash_below_pi_fourth_rigidity a b law small
    · exact g.nash_one_turn_similarity_rigidity a b turns law middle
  have kn : K≠0 := by
    intro eq
    rcases tr with pos|neg <;> rw [eq,zero_mul] at * <;> linarith [Real.pi_pos]
  obtain ⟨O,A,nz,rep⟩ := c.low_bending_circle_parametrization K kn hk
  exact ⟨K,O,A,tr,nz,rep⟩

/-- The same conclusion directly from an arbitrary infinitesimal similarity
generator, including an arbitrary constant translation. -/
theorem nash_all_similarity_generators (a b vx vy : ℝ)
    (law : ∀s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s)
    (cap : c.period*(∫s in 0..c.period,c.k s^2)<Real.pi^4 ∨
      (((∫s in 0..c.period,c.k s)=2*Real.pi ∨ (∫s in 0..c.period,c.k s)= -(2*Real.pi)) ∧
        c.period*(∫s in 0..c.period,c.k s^2)≤(57069/5000)*Real.pi^2)) :
    ∃ (K : ℝ) (O A : ℂ), (K*c.period=2*Real.pi ∨ K*c.period= -(2*Real.pi)) ∧
      A≠0 ∧ ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*Complex.I=O+A*Complex.exp (((K*s:ℝ):ℂ)*Complex.I) := by
  by_cases zero : a^2+b^2=0
  · have ha : a=0 := by nlinarith only [zero,sq_nonneg b,sq_nonneg a]
    have hb : b=0 := by nlinarith only [zero,sq_nonneg a,sq_nonneg b]
    exact False.elim (c.no_closed_translator_position_force vx vy (fun s => by
      simpa [ha,hb] using law s))
  · let x₀ := (-a*vx-b*vy)/(a^2+b^2)
    let y₀ := (b*vx-a*vy)/(a^2+b^2)
    apply c.nash_only_singly_covered_circles a b x₀ y₀ _ cap
    intro s
    rw [law]
    dsimp only [normalSupport,tangentSupport,x₀,y₀]
    field_simp [zero]
    ring

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.nash_all_similarity_generators
