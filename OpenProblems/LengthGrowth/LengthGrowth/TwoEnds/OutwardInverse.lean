import LengthGrowth.TwoEnds.LowMoments

/-! # Continuous inversion of the monotone outward coordinate with time as parameter -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Grid
variable {ξ ε z : ℝ}

namespace Panel
variable (P : Panel) (F : Frame)

theorem Good.expansion (h : P.Good) (t u : ℝ) :
    P.X t u = Chart.coord (P.L t) (P.b t) (P.L t*u) := by
  have v := (zero_lt_one.trans_le (h.safe t).length).ne'
  simp only [X,Chart.coord,Chart.tail,cutoff,mul_div_cancel_left₀ _ v]

theorem Good.mono (h : P.Good) (t : ℝ) : StrictMono (P.X t) := by
  intro u v k
  rw [h.expansion P t u,h.expansion P t v]
  exact Chart.mono (h.safe t).length (h.safe t).small
    (mul_lt_mul_of_pos_left k (zero_lt_one.trans_le (h.safe t).length))

theorem Good.onto (h : P.Good) (t : ℝ) : Function.Surjective (P.X t) := by
  have c : Continuous (Chart.coord (P.L t) (P.b t)) :=
    continuous_iff_continuousAt.mpr fun u => (Chart.space _ _ u).continuousAt
  have k := (h.safe t).length
  have v := (zero_lt_one.trans_le k).ne'
  have hi : Tendsto (Chart.coord (P.L t) (P.b t)) atTop atTop := by
    apply (tendsto_atTop_add_const_right atTop (P.b t) tendsto_id).congr'
    filter_upwards [eventually_ge_atTop (3*P.L t/4)] with s hs
    exact (Chart.last (r := 0) (w := 0) k _ hs).1.symm
  have lo : Tendsto (Chart.coord (P.L t) (P.b t)) atBot atBot := by
    apply tendsto_id.congr'
    filter_upwards [eventually_le_atBot (11*P.L t/20)] with s hs
    exact (Chart.origin (r := 0) (w := 0) k _ hs).1.symm
  intro y
  obtain ⟨s,e⟩ := c.surjective hi lo y
  exact ⟨s / P.L t,by rw [h.expansion P,mul_div_cancel₀ _ v,e]⟩

def inverse (t : ℝ) := Function.invFun (P.X t)

theorem Good.inv (h : P.Good) (t y : ℝ) : P.X t (P.inverse t y) = y :=
  Function.rightInverse_invFun (h.onto P t) y

theorem Good.back (h : P.Good) (t s : ℝ) : P.inverse t (P.X t s) = s :=
  (h.mono P t).injective (h.inv P t _)

theorem Good.inverse_cont (h : P.Good) : Continuous (Function.uncurry P.inverse) := by
  have c (s : ℝ) : Continuous (fun y : ℝ × ℝ => P.X y.1 s) :=
    ((h.stretch.c.comp continuous_fst).mul continuous_const).add
      ((h.slide.c.comp continuous_fst).mul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_order.mpr
  constructor
  · intro s hs
    have j : P.X y.1 s < y.2 := ((h.mono P y.1) hs).trans_eq (h.inv P _ _)
    filter_upwards [((c s).continuousAt.eventually_lt continuous_snd.continuousAt j)]
      with p hp
    exact (h.mono P p.1).lt_iff_lt.mp (hp.trans_eq (h.inv P p.1 p.2).symm)
  intro s hs
  have j : y.2 < P.X y.1 s := (h.inv P _ _).symm.trans_lt ((h.mono P y.1) hs)
  filter_upwards [continuous_snd.continuousAt.eventually_lt (c s).continuousAt j] with p hp
  exact (h.mono P p.1).lt_iff_lt.mp ((h.inv P p.1 p.2).trans_lt hp)

end Panel
end Grid
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Grid.Panel.Good.inverse_cont
