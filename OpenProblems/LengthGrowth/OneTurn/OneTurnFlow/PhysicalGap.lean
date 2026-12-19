import OneTurnFlow.Coordinates
import SolitonClassification.OneTurn.Uniform

/-! # From the one-turn slice estimate to a forward-invariant sublevel -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


open NashConstants
variable {n s : ℝ}

theorem slice (p : ClosedFrenetCurve) (hn : n=1 ∨ n= -1)
    (turn : (∫ s in (0:ℝ)..p.period,p.curvature s)=2*π*n)
    (lo : tau^2 < 2*p.energy*p.period)
    (hi : 2*p.energy*p.period ≤ 16*π^2) :
    tau^4/1000*(2*p.energy*p.period-tau^2) ≤
      p.period^4*(p.period*p.dissipation-p.energy*(∫ s in (0:ℝ)..p.period,p.curvature s*p.force s)) := by
  rcases le_total (2*p.energy*p.period) (36*π) with low|high
  · obtain ⟨m,v,i⟩ := unit_turn hn
    have a : 74 ≤ allowance n := by
      rcases hn with rfl|rfl
      · exact allowance_one
      rw [allowance_neg];exact allowance_one
    have b : 2*p.energy*p.period ≤ (2*π*n)^2+allowance n := by
      rw [m,tau]
      linarith only [a,low,Minimum.price]
    simpa only [m,v] using p.deficit_bending_gap i turn (by rwa [m]) b
  obtain ⟨k,hk,m⟩ := turn_level p hn turn
  have t := OneTurn.excess_loss (asPlane p) hk m
    (by rwa [product_match]) (by rwa [product_match])
  rw [product_match,square_match,bending_match,work_match,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at t
  exact t.le

variable (c : ForwardImmersion) (hf : c.IsNormalFEF)
include hf

theorem rate (hn : n=1 ∨ n= -1)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n)
    (hs : 0 ≤ s) (lo : tau^2 < 2*c.normalizedProduct s)
    (hi : 2*c.normalizedProduct s ≤ 16*π^2) :
    tau^4/1000*(2*c.normalizedProduct s-tau^2) ≤
      c.length s^4*(c.length s*c.dissipation s-c.energy s*c.lengthRate s) := by
  let g := c.regularPositionAt hs
  let p := g.closedFrenetCurve
  have e : p.energy=c.energy s := g.closedFrenetCurve_energy
  have d : p.dissipation=c.dissipation s := g.closedFrenetCurve_dissipation
  have l : p.period=c.length s := rfl
  have j : (∫ x in 0..p.period,p.curvature x*p.force x)=c.lengthRate s :=
    g.arclength_integral_curvature_force
  have u : 2*p.energy*p.period=2*c.normalizedProduct s := by
    rw [e,l,normalizedProduct];ring
  have a := slice p hn ((c.nash_closed_turn_at hf hs).trans turn) (by rwa [u]) (by rwa [u])
  rwa [u,e,d,j,l] at a

theorem barrier (hn : n=1 ∨ n= -1)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n)
    (initial : 2*c.normalizedProduct 0 ≤ 16*π^2) (t : ℝ) (ht : 0 ≤ t) :
    2*c.normalizedProduct t ≤ 16*π^2 := by
  apply DefectFour.sublevel_forward ht (continuousOn_const.mul c.normalizedProduct_continuousOn) initial
  intro s hs eq
  change 2*c.normalizedProduct s=16*π^2 at eq
  have hi : tau^2 < 2*c.normalizedProduct s := by
    rw [eq,tau];nlinarith only [sq_pos_of_pos pi_pos]
  have r := rate c hf hn turn hs hi eq.le
  have pr := lt_of_lt_of_le (mul_pos (div_pos (pow_pos tp 4) (by norm_num : (0:ℝ)<1000))
    (sub_pos.mpr hi)) r
  have q := pos_of_mul_pos_right pr (by positivity)
  refine ⟨2*(c.energy s*c.lengthRate s-c.length s*c.dissipation s),by linarith only [q],?_⟩
  exact (c.normalizedProduct_right_derivative hf hs).const_mul 2

theorem gap (hn : n=1 ∨ n= -1)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n)
    (initial : 2*c.normalizedProduct 0 ≤ 16*π^2) : c.HasDeficitGap := by
  intro s hs
  have tr : c.initialAbsoluteTurning=|2*π*n| := congrArg abs turn
  have c2 : c.initialAbsoluteTurning^2=tau^2 := by rw [tr,sq_abs,(unit_turn hn).1]
  have c4 : c.initialAbsoluteTurning^4=tau^4 := by
    rw [show c.initialAbsoluteTurning^4=(c.initialAbsoluteTurning^2)^2 by ring,c2];ring
  have floor (t : ℝ) (ht : 0 ≤ t) : tau^2 ≤ 2*c.normalizedProduct t := by
    have a := pow_le_pow_left₀ (abs_nonneg _) (c.multicover_floor ht) 2
    rwa [c.rootBending_sq ht,c2] at a
  rw [multicoverOscillation,c2,c4]
  rcases (floor s hs.le).lt_or_eq with h|h
  · exact rate c hf hn turn hs.le h (barrier c hf hn turn initial s hs.le)
  have m : IsLocalMin c.normalizedProduct s := by
    filter_upwards [lt_mem_nhds hs] with x hx
    linarith only [h,floor x (le_of_lt hx)]
  have hd := m.hasDerivAt_eq_zero (c.normalizedProduct_hasDerivAt_normal hf hs)
  rw [h,sub_self,mul_zero]
  exact mul_nonneg (by positivity) (by linarith only [hd])

end OneTurnFlow

#print axioms OneTurnFlow.slice
#print axioms OneTurnFlow.rate
#print axioms OneTurnFlow.barrier
#print axioms OneTurnFlow.gap
