import SolitonClassification.OneTurn.Obstruction

/-! # Reduction to the vertices of an energy triangle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


variable {d u z Y A B C L α r s x H U c : ℝ}

/-- Positivity at (1/2,1/4), (1/2,d/2) and (1,d)/(1+2d) suffices.
The coefficients below are unnormalized barycentric coordinates. -/
theorem triangle (o : Obstruction d u z Y)
    (one : 0 < 4*A+2*B+C) (two : 0 < 2*A+B+d*C)
    (three : 0 < (1+2*d)*A+B+d*C) :
    0 < A+B*u+C*z := by
  have i := sub_nonneg.mpr o.zu
  have j : 0 ≤ 1-u-2*z := by linarith only [o.budget]
  have k : 0 ≤ 2*u-1 := by linarith only [o.lo]
  have a := mul_nonneg i one.le
  have b := mul_nonneg j two.le
  have c := mul_nonneg k three.le
  have p : 0 < (1-2*d)*(A+B*u+C*z) := by
    rcases i.eq_or_lt with e|e
    · rcases j.eq_or_lt with f|f
      · have m : 0 < 2*u-1 := by
          by_contra! w
          have t : 2*u=1 := le_antisymm (by linarith only [w]) (by linarith only [k])
          linarith only [o.cut,e,f,t,congrArg (fun y : ℝ => d*y) t]
        linarith only [a,b,mul_pos m three]
      linarith only [a,mul_pos f two,c]
    linarith only [mul_pos e one,b,c]
  exact pos_of_mul_pos_right p (by linarith only [o.cut])

/-- Parameters for the force and closure tests, respectively. -/
structure Row where
  L : ℝ
  α : ℝ
  r : ℝ
  s : ℝ
  x : ℝ
  H : ℝ
  U : ℝ
  c : ℝ

namespace Row
variable {p : Row}

def gain (p : Row) (d : ℝ) := yGain d p.L p.α p.r p.s p.x
def base (p : Row) (d : ℝ) :=
  (p.U^2-1)*offset d p.r p.s-p.gain d*((fixedCost d p.H p.U p.c+massCost p.U p.c*d)/4+1)
def turn (p : Row) (d : ℝ) :=
  p.gain d*(fixedCost d p.H p.U p.c+massCost p.U p.c*d/2)-(p.U^2-1)*uCost d p.r
def mass (p : Row) (d : ℝ) :=
  p.gain d*massCost p.U p.c/2-(p.U^2-1)*zCost d p.L p.α p.r p.s p.x

structure Good (p : Row) (d : ℝ) : Prop where
  bonus_nn : 0 ≤ bonus d p.L p.α
  y_nn : 0 ≤ p.gain d
  cost_nn : 0 ≤ fixedCost d p.H p.U p.c
  first : 0 < 4*p.base d+2*p.turn d+p.mass d
  second : 0 < 2*p.base d+p.turn d+d*p.mass d
  third : 0 < (1+2*d)*p.base d+p.turn d+d*p.mass d

structure Valid (p : Row) (a : ℝ) : Prop where
  L_nn : 0 ≤ p.L
  α_pos : 0 < p.α
  s_pos : 0 < p.s
  x_nn : 0 ≤ p.x
  U_gt : 1 < p.U
  c_nn : 0 ≤ p.c
  H_nn : 0 ≤ p.H
  top : p.U*p.H ≤ 1.09*p.c
  hit : p.H*(1-(1+a)^2/4) < a
  pos : 0 < a

theorem rule {a : ℝ} (v : Valid p a) (i : a ≤ d) (g : Good p d)
    (o : Obstruction d u z Y) : False := by
  have l := o.line _ _ _ p.r _ _ le_rfl v.L_nn v.α_pos v.s_pos v.x_nn g.bonus_nn
  have z₁ : p.H*(1-(1+d)^2/4) < d := by
    have m : (1+a)^2 ≤ (1+d)^2 := pow_le_pow_left₀ (by linarith only [v.pos])
      (by linarith only [i]) 2
    linarith only [v.hit,i,mul_le_mul_of_nonneg_left m v.H_nn]
  have k := o.heavy p.H p.U p.c (v.pos.trans_le i) v.U_gt v.c_nn v.H_nn v.top z₁ g.cost_nn
  have x₁ := triangle (A:=p.base d) (B:=p.turn d) (C:=p.mass d) o g.first g.second g.third
  have f := mul_le_mul_of_nonneg_left k g.y_nn
  have b := mul_le_mul_of_nonneg_left l (show 0 ≤ p.U^2-1 by nlinarith only [v.U_gt])
  unfold base turn mass at x₁
  unfold gain at x₁ f
  linarith only [x₁,f,b]

end Row

theorem light_rule (o : Obstruction d u z Y) (h : d ≤ 0.355) : False := by
  have a := o.line 0.355 2.33 1.28 1.07 1.66 0.763 h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [bonus,R])
  have v := o.light 1.307 0.936
  have x : 0 ≤ z := (mul_nonneg o.dn (by linarith only [o.lo] : 0 ≤ u)).trans o.zu
  norm_num [offset,uCost,yGain,zCost,bonus,R] at a
  linarith only [a,v,x,o.budget,o.lo,o.hi]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.triangle
#print axioms ClosedSimilarity.OneTurn.Row.rule
#print axioms ClosedSimilarity.OneTurn.light_rule
