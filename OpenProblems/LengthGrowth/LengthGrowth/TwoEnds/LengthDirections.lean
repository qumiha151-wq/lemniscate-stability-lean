import LengthGrowth.TwoEnds.Displacements

/-! # Derivatives of both offsets in the original time-dependent length equations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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

variable {p q : Speed}

theorem trace_add (b c : Speeds) :
    traceSpeed (b+c) =ᵐ[half] traceSpeed b + traceSpeed c := by
  filter_upwards [Lp.coeFn_add b.1 c.1,Lp.coeFn_add b.2 c.2] with t p q
  exact Prod.ext p q

theorem shift_derivative (k : 0 < η) (b : Speeds) :
    ∀ᵐ t ∂half, HasDerivAt (shiftBy η b) (fade η t • traceSpeed b t) t := by
  filter_upwards [position_derivative k b.1,position_derivative k b.2] with t p q
  exact p.prodMk q

theorem shift_exact {b : Speeds} {f : ℝ → Targets}
    (e : traceSpeed b =ᵐ[half] f) (c : Continuous f) (ht : 0 < t) :
    HasDerivAt (shiftBy η b) (fade η t • f t) t :=
  (position_smooth_rate (p := b.1) (e.mono fun _ h => congrArg Prod.fst h)
    c.fst ht).prodMk
    (position_smooth_rate (p := b.2) (e.mono fun _ h => congrArg Prod.snd h) c.snd ht)

theorem length_derivative (V : PairGamma a R l m η C)
    (h : Matching.Front a) (p : 1 ≤ l) (q : 1 ≤ m) (k : 0 < η)
    {Y : PairFields} {f g : ℝ → LowJet} (hf : Follows Y.1 f) (hg : Follows Y.2 g) (b : Speeds) :
    ∀ᵐ t ∂half, HasDerivAt (shiftBy η (b + V.T Y))
      (fade η t • traceSpeed b t + velocities a (lengthAt l a.w t) (lengthAt m a.w t)
        (exp (-η*t) • (f t,g t))) t := by
  filter_upwards [half_pos,shift_derivative k (b + V.T Y),trace_add b (V.T Y),
    (V.path hf hg).2] with t ht d r s
  rw [r,Pi.add_apply,s,smul_add,physical_rates h p q ht.le] at d
  exact d

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.shift_derivative
#print axioms LengthGrowth.TwoEnds.Motion.shift_exact
#print axioms LengthGrowth.TwoEnds.Motion.length_derivative
