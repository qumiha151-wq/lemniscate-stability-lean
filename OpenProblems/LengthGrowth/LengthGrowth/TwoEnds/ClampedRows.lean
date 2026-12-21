import LengthGrowth.TwoEnds.LowCoefficients

/-! # Bounded extensions of the five coefficients to the full space and time half-lines -/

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

def clamp (L : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t s : ℝ) :=
  f (max t 0) (min (max s 0) (L (max t 0)))

theorem clamp_cont (c : Continuous L) (h : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (clamp L f)) := by
  have p : Continuous (fun z : ℝ × ℝ => max z.1 0) := continuous_fst.max continuous_const
  have q : Continuous (fun z : ℝ × ℝ => max z.2 0) := continuous_snd.max continuous_const
  exact h.comp (p.prodMk (q.min (c.comp p)))

theorem clamp_eq (ht : 0 ≤ t) (hs : s ∈ Icc 0 (L t)) :
    clamp L f t s = f t s := by
  rw [clamp,max_eq_left ht,max_eq_left hs.1,min_eq_left hs.2]

def Multiplication (f : ℝ → ℝ → ℝ) (p q : Forcing) :=
  ∀ᵐ t ∂half, ∀ᵐ s ∂half, q t s = (f t s : ℂ) * p t s

open scoped Classical in
def act (f : ℝ → ℝ → ℝ) (p : Forcing) :=
  if h : ∃ q, Multiplication f p q then h.choose else 0

theorem Multiplication.unique {r : Forcing} (e : Multiplication f p q)
    (h : Multiplication f p r) : q = r := by
  apply Lp.ext
  filter_upwards [e,h] with t u v
  apply Lp.ext
  filter_upwards [u,v] with s i j
  exact i.trans j.symm

theorem act_spec (h : Continuous (Function.uncurry f)) (b : 0 ≤ B)
    (e : ∀ t s, |f t s| ≤ B) (p : Forcing) :
    Multiplication f p (act f p) ∧ ‖act f p‖ ≤ B*‖p‖ ∧
      (Edge.realLoad p = p → Edge.realLoad (act f p) = act f p) := by
  obtain ⟨M⟩ := Join.mult f h b e
  have z : Multiplication f p (M.T p) := M.formula p
  have i : ∃ q, Multiplication f p q := ⟨_,z⟩
  have a : Multiplication f p (act f p) := by rw [act,dif_pos i]; exact i.choose_spec
  rw [a.unique z]
  exact ⟨z,M.T.le_of_opNorm_le M.bound p,fun v => by rw [M.real,v]⟩

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.clamp_cont
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.act_spec
