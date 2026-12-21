import LengthGrowth.TwoEnds.SobolevRow
import LengthGrowth.TwoEnds.WholeForcing

/-! # Whole-line H2 compatibility holds at every time including the initial slice -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

variable (c : Chart (farL a.w + J) η) (b : Chart (farEven a.w + K) η)

def fillLow (x : LowJet) : Jet := ![x 0,x 1,x 2,0,0]

theorem combineLow_h2 {o e : LowJet}
    (u : ∀ i : Fin 2, Linked (o i.castSucc) (o i.succ))
    (v : ∀ i : Fin 2, Linked (e i.castSucc) (e i.succ))
    (p : rep (o 0) (o 1) 0 = 0) (q : rep (e 1) (e 2) 0 = 0) :
    WholeH2 (combineLow (o,e)) := by
  let x := fillLow e
  let y := fillLow o
  have h : boundary y 0 = 0 := p
  have k : boundary x 1 = 0 := q
  intro i
  fin_cases i
  · exact glue_row (x := x+y) (y := x-y) 0 ((v 0).add (u 0)) ((v 0).sub (u 0))
      (by rw [tag_add,tag_sub,h]; norm_num)
  · exact glue_row (x := x+y) (y := x-y) 1 ((v 1).add (u 1)) ((v 1).sub (u 1))
      (by rw [tag_add,tag_sub,k]; norm_num)

theorem center_h2 (g : WholeLoad) (t : ℝ) : WholeH2 (traceMap c b t g) := by
  have p := c.trace (loadOdd g)
  have q := b.trace (loadEven g)
  exact combineLow_h2 (o := c.U t (loadOdd g)) (e := b.U t (loadEven g))
    (p.spatial (fun d => d.property.1) t) (q.spatial (fun d => d.property.1) t)
    (p.odd_zero t) (q.even_zero t)

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.combineLow_h2
#print axioms LengthGrowth.TwoEnds.center_h2
