import SolitonClassification.NashPhysicalThreshold
import SolitonClassification.LowBendingProfileRigidity

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem nash_bending_negative_turn_strict
    (turning : (∫ s in 0..c.period,c.curvature s)= -(2*Real.pi))
    (above : 4*Real.pi^2<2*c.energy*c.period)
    (below : 2*c.energy*c.period≤(57069/5000)*Real.pi^2) :
    c.energy*(∫ s in 0..c.period,c.curvature s*c.force s)<c.period*c.dissipation := by
  have t : (∫ s in 0..c.bendingReflection.period,c.bendingReflection.curvature s)=2*Real.pi := by
    change (∫ s in 0..c.period,-c.curvature s)=_
    rw [intervalIntegral.integral_neg,turning,neg_neg]
  have h := c.bendingReflection.nash_bending_one_turn_strict t
    (by rwa [c.bending_reflection_energy]) (by rwa [c.bending_reflection_energy])
  rw [c.bending_reflection_energy,c.bending_reflection_dissipation] at h
  simp only [c.bending_reflection_force] at h
  change c.energy*(∫ s in 0..c.period,(-c.curvature s)*(-c.force s))<c.period*c.dissipation at h
  simpa only [neg_mul_neg] using h

end ClosedSimilarity.LowBending.ClosedFrenetCurve

namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (c : ClosedUnitFrenetCurve)

/-- Every once-turning native dilation-rotation profile of normalized bending
at most the comparison-curve threshold has constant curvature and makes one full turn. -/
theorem nash_one_turn_similarity_rigidity (a b : ℝ)
    (turns : (∫s in 0..c.period,c.k s)=2*Real.pi ∨ (∫s in 0..c.period,c.k s)= -(2*Real.pi))
    (shape : ∀s, c.force s= -a*c.normalSupport s-b*c.tangentSupport s)
    (cap : c.period*(∫ s in 0..c.period,c.k s^2)≤(57069/5000)*Real.pi^2) :
    ∃ K : ℝ, (K*c.period=2*Real.pi ∨ K*c.period= -(2*Real.pi)) ∧ ∀s,c.k s=K := by
  let p := c.lowBendingCurve
  let z := c.lowBendingSupport a b shape
  have B : z.bending=2*p.energy := by
    change (∫ s in 0..c.period,c.k s^2)=2*((∫ s in 0..c.period,c.k s^2)/2); ring
  have fs : ∀s,p.force s=z.force s := shape
  have ej := z.integral_k_force
  change (∫ s in 0..c.period,c.k s*z.force s)=a*c.period at ej
  have j : (∫ s in 0..p.period,p.curvature s*p.force s)=a*p.period := by
    simp_rw [fs]; exact ej
  have ds : p.dissipation=a*p.energy := by
    unfold LowBending.ClosedFrenetCurve.dissipation
    simp_rw [fs]
    change z.forceSquare=a*p.energy
    rw [z.forceSquare_eq,B]; ring
  have pcap : 2*p.energy*p.period≤(57069/5000)*Real.pi^2 := by
    change 2*((∫ s in 0..c.period,c.k s^2)/2)*c.period≤_
    linarith only [cap]
  have exactfloor : 2*p.energy*p.period=4*Real.pi^2 := by
    have lo := p.sharp_energy_length
    by_contra! hn
    have greater : 4*Real.pi^2<2*p.energy*p.period := by
      have le : 4*Real.pi^2≤2*p.energy*p.period := by linarith
      exact lt_of_le_of_ne le (Ne.symm hn)
    have h : p.energy*(∫s in 0..p.period,p.curvature s*p.force s)<p.period*p.dissipation := by
      rcases turns with pos|neg
      · exact p.nash_bending_one_turn_strict pos greater pcap
      · exact p.nash_bending_negative_turn_strict neg greater pcap
    rw [j,ds] at h; linarith
  let K := (∫ s in 0..c.period,c.k s)/c.period
  have km : c.period*K=(∫ s in 0..c.period,c.k s) := by
    dsimp only [K]; field_simp [c.period_pos.ne']
  have one : K*c.period=2*Real.pi ∨ K*c.period= -(2*Real.pi) := by
    simpa only [mul_comm K c.period,km] using turns
  refine ⟨K,one,?_⟩
  have two := (LowBending.BendingSublevel.centered_moments c.continuous_k km.symm).2.1
  have sq : (K*c.period)^2=4*Real.pi^2 := by rcases one with h|h <;> rw [h] <;> ring
  change (∫ s in 0..c.period,c.k s^2)=c.period*K^2+(∫ s in 0..c.period,(c.k s-K)^2) at two
  change 2*((∫ s in 0..c.period,c.k s^2)/2)*c.period=4*Real.pi^2 at exactfloor
  have zero : (∫ s in 0..c.period,(c.k s-K)^2)=0 := by
    apply (mul_eq_zero.mp (show c.period*(∫ s in 0..c.period,(c.k s-K)^2)=0 by
      linarith only [exactfloor,sq,congrArg (fun x:ℝ => x*c.period) two])).resolve_left c.period_pos.ne'
  have interval := ClosedSimilarity.continuous_nonneg_zero_of_integral_zero c.period_pos
    ((c.continuous_k.sub continuous_const).pow 2) (fun s _ => sq_nonneg (c.k s-K)) zero
  intro s
  obtain ⟨t,ht,eq⟩ := c.periodic_k.exists_mem_Ico₀ c.period_pos s
  rw [eq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (interval t ⟨ht.1,ht.2.le⟩))

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.nash_one_turn_similarity_rigidity
