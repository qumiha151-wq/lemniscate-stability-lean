import SolitonClassification.Paired.Scaling

/-! # The two center visits and the half-period -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem joined (u : Units α b) : Joined (h.rise u) (h.fall u) := by
  constructor <;> simp [rise,fall,Units.v,Units.w,Units.G,u.div,z.periodic_p l,
    z.periodic_q l,z.periodic_v l]

theorem size (u : Units α b) : (h.rise u).size+(h.fall u).size=L*u.m := by
  simp only [Leaf.size,rise,fall]
  ring

theorem energy (u : Units α b) : ((h.rise u).size+(h.fall u).size)*
    ((h.rise u).bend+(h.fall u).bend) ≤ 36*π := by
  rw [h.size u]
  simp only [Leaf.bend,rise,fall]
  rw [u.energy,u.reverse_energy,←add_div,split_energy z l r,mul_assoc,
    mul_div_cancel₀ _ u.pos.ne']
  exact h.cap

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem centers : b=0 ∧ angle z l r=3*π/2 ∧ z.p l=0 ∧ z.q l=0 ∧ z.p r=0 ∧ z.q r=0 := by
  let u : Units α b := units (z.dilation_pos h.lp)
  obtain ⟨e,f,⟨a,c,d,g⟩,_⟩ := (h.joined u).exact_pair (h.energy u)
  have b0 := u.spin.symm
  rw [e,zero_mul] at b0
  have t : angle z l r=3*π/2 := by linarith [(div_eq_iff pi_pos.ne').mp f]
  obtain ⟨x,y⟩ := u.center z (l:=l) a c
  exact ⟨b0,t,x,y,u.center z (l:=r) d g⟩

theorem oscillations :
    (∀ s ∈ Ioo l r, 0 < z.k s) ∧ (∀ s ∈ Ioo r (l+L), z.k s < 0) := by
  let u : Units α b := units (z.dilation_pos h.lp)
  obtain ⟨_,_,_,_,p,q⟩ := (h.joined u).exact_pair (h.energy u)
  constructor
  · intro s hs
    have v := p (s*u.m) ⟨mul_lt_mul_of_pos_right hs.1 u.pos,mul_lt_mul_of_pos_right hs.2 u.pos⟩
    change 0 < u.k z (s*u.m) at v
    rw [Units.k,u.div,lt_div_iff₀ u.pos,zero_mul] at v
    exact v
  intro s hs
  have v := q (-(s*u.m)) ⟨neg_lt_neg (mul_lt_mul_of_pos_right hs.2 u.pos),
    neg_lt_neg (mul_lt_mul_of_pos_right hs.1 u.pos)⟩
  change 0 < -(u.k z (-(-(s*u.m)))) at v
  rw [neg_neg,neg_pos,Units.k,u.div,div_lt_iff₀ u.pos,zero_mul] at v
  exact v

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem midpoint : r=l+L/2 := by
  obtain ⟨e,_,i,j,_⟩ := h.centers
  subst b
  have kl := (z.centered_half_marker h.kl i j).1
  have g := h.lp
  rcases lt_trichotomy r (l+L/2) with u|u|u
  · exact False.elim ((h.oscillations.2 _ ⟨u,by linarith⟩).ne kl)
  · exact u
  exact False.elim ((h.oscillations.1 _ ⟨by linarith,u⟩).ne' kl)

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- The equation at an arbitrary proposed center. -/
def Motion (C : ClosedUnitFrenetCurve) (α b x y : ℝ) : Prop :=
  ∀ s,C.positionForce s = -α*(-(C.x s-x)*C.ty s+(C.y s-y)*C.tx s)
    - b*((C.x s-x)*C.tx s+(C.y s-y)*C.ty s)

namespace Motion
variable {C : ClosedUnitFrenetCurve} {α b x y s : ℝ} (h : Motion C α b x y)

def orbit : PeriodicSupportProfile α b C.period :=
  (C.lowBendingRecenter x y).centeredSupportProfile (by
    intro t
    have e : (C.lowBendingRecenter x y).positionForce=C.positionForce := by
      rw [ClosedUnitFrenetCurve.positionForce_eq,C.positionForce_eq]
      rfl
    rw [e]
    exact h t)

theorem curvature : h.orbit.k=C.positionCurvature := C.positionCurvature_eq.symm

theorem hit (i : h.orbit.k s=0) (j : h.orbit.p s=0) (k : h.orbit.q s=0) :
    Hit C x y s := by
  change -(C.x s-x)*C.ty s+(C.y s-y)*C.tx s=0 at j
  change (C.x s-x)*C.tx s+(C.y s-y)*C.ty s=0 at k
  rw [h.curvature] at i
  refine ⟨i,?_,?_⟩
  · linear_combination C.tx s*k-C.ty s*j-(C.x s-x)*C.unit s
  linear_combination C.ty s*k+C.tx s*j-(C.y s-y)*C.unit s

end Motion

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Motion
variable {C : ClosedUnitFrenetCurve} {α b x y l r : ℝ} (h : Motion C α b x y)
variable (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π)
    (sign : TwoArcs C.positionCurvature C.period l r)
include h zero cap sign

theorem pair : Circuit h.orbit l r := by
  refine ⟨?_,?_,?_⟩ <;> rw [h.curvature] <;> assumption

theorem marked : b=0 ∧ r=l+C.period/2 ∧ Hit C x y l ∧ Hit C x y r := by
  have g := h.pair zero cap sign
  obtain ⟨e,_,i,j,p,q⟩ := g.centers
  exact ⟨e,g.midpoint,h.hit g.kl i j,h.hit g.kr p q⟩

theorem signed_turn : (∫ s in l..r,C.positionCurvature s)=3*π/2 := by
  rw [←h.curvature]
  exact (h.pair zero cap sign).centers.2.1

theorem strict :
    (∀ s ∈ Ioo l r,0 < C.positionCurvature s) ∧
    (∀ s ∈ Ioo r (l+C.period),C.positionCurvature s < 0) := by
  rw [←h.curvature]
  exact (h.pair zero cap sign).oscillations

end Motion

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Circuit.joined
#print axioms ClosedSimilarity.Paired.Circuit.size
#print axioms ClosedSimilarity.Paired.Circuit.energy
#print axioms ClosedSimilarity.Paired.Circuit.centers
#print axioms ClosedSimilarity.Paired.Circuit.oscillations
#print axioms ClosedSimilarity.Paired.Circuit.midpoint
#print axioms ClosedSimilarity.Paired.Motion.curvature
#print axioms ClosedSimilarity.Paired.Motion.hit
#print axioms ClosedSimilarity.Paired.Motion.pair
#print axioms ClosedSimilarity.Paired.Motion.marked
#print axioms ClosedSimilarity.Paired.Motion.signed_turn
#print axioms ClosedSimilarity.Paired.Motion.strict
