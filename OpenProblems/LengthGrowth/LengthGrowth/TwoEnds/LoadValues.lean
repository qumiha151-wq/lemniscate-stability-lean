import LengthGrowth.TwoEnds.ControlLoads

/-! # Recovering the real forcing on the unextended interval -/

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


namespace Gauge
variable {f g : ℝ → ℝ → ℝ} {p q : Forcing}

def Value (L : ℝ → ℝ) (p : Forcing) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ s ∂half, s < L t → (p t s).re = f t s

theorem Value.add (u : Value L p f) (v : Value L q g) :
    Value L (p+q) (fun t s => f t s + g t s) := by
  filter_upwards [u,v,Lp.coeFn_add p q] with t i j e
  filter_upwards [i,j,Lp.coeFn_add (p t) (q t)] with s h k a hs
  rw [e,Pi.add_apply,a,Pi.add_apply,Complex.add_re,h hs,k hs]

theorem Value.neg (u : Value L p f) :
    Value L (-p) (fun t s => -f t s) := by
  filter_upwards [u,Lp.coeFn_neg p] with t i e
  filter_upwards [i,Lp.coeFn_neg (p t)] with s h a hs
  rw [e,Pi.neg_apply,a,Pi.neg_apply,Complex.neg_re,h hs]

theorem Value.congr (u : Value L p f)
    (e : ∀ t, 0 < t → ∀ s, 0 < s → s < L t → f t s = g t s) :
    Value L p g := by
  filter_upwards [u,half_pos] with t i ht
  filter_upwards [i,half_pos] with s h hs z
  exact (h z).trans (e t ht s hs z)

theorem piece_value (S : Strip a η C) (i : Fin 5) (hx : S.In x) :
    Value S.len (S.P.piece i x) (fun t s =>
      S.P.coefficient i x t s * ((S.P.space x).1 i t s).re) := by
  filter_upwards [(S.piece_real i hx).1,half_pos] with t p ht
  filter_upwards [p,half_pos] with s e hs u
  rw [e,Wing.capped,clamp_eq (L := lengthAt S.l a.w) ht.le ⟨hs.le,u.le⟩,Complex.re_ofReal_mul]

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Value.add
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.piece_value
