import LengthGrowth.TwoEnds.ArcCalculus

/-! # The three higher physical derivatives on almost every section -/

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

open Arc Chart Differential
namespace Shape
variable {b : ℝ} {V : Fin 5 → ℝ → ℝ}


def one (a : Profile) (l b : ℝ) (V : Fin 5 → ℝ → ℝ) (s : ℝ) :=
  K a l 1 s + z l b s * V 1 s

def two (a : Profile) (l b : ℝ) (V : Fin 5 → ℝ → ℝ) (s : ℝ) :=
  K a l 2 s + Differential.second (z l b s) (change 2 l b s) (V 1 s) (V 2 s)

def three (a : Profile) (l b : ℝ) (V : Fin 5 → ℝ → ℝ) (s : ℝ) :=
  K a l 3 s + third (z l b s) (change 2 l b s) (change 3 l b s) (V 1 s) (V 2 s) (V 3 s)

def four (a : Profile) (l b : ℝ) (V : Fin 5 → ℝ → ℝ) (s : ℝ) :=
  K a l 4 s + fourth (z l b s) (change 2 l b s) (change 3 l b s) (change 4 l b s)
    (V 1 s) (V 2 s) (V 3 s) (V 4 s)

theorem Allowed.push (h : Allowed l b) (a : Profile) (i : ℕ) (s r : ℝ) :
    K a l (i+1) s + r / z l b s = jac l b s * (K a l (i+1) s + r) := by
  rw [mul_add,h.fixed,z,div_inv_eq_mul,mul_comm r]

variable (a) (h : Allowed l b) (dV : ∀ i : Fin 4, Link l (V i.castSucc) (V i.succ))
include h dV

theorem one_link : Link l (one a l b V) (fun s => jac l b s * two a l b V s) := by
  have p := profile a l 1
  have u : Link l (V 1) (V 2) := dV 1
  refine ⟨p.ac.add (h.ac.mul u.ac),?_⟩
  filter_upwards [p.rate,u.rate] with s k e
  exact (k.add (first_rule (h.dz s) e (inv_ne_zero (h.nonzero s)))).congr_deriv
    (h.push a 1 s _)

theorem two_link : Link l (two a l b V) (fun s => jac l b s * three a l b V s) := by
  have p := profile a l 2
  have u : Link l (V 1) (V 2) := dV 1
  have v : Link l (V 2) (V 3) := dV 2
  refine ⟨p.ac.add (((ac_pow h.ac 2).mul v.ac).sub
    (((ac_change 2 l b).mul (ac_pow h.ac 3)).mul u.ac)),?_⟩
  filter_upwards [p.rate,u.rate,v.rate] with s k e f
  exact (k.add (second_rule (h.dz s) (change_rule 2 l b s) e f
    (inv_ne_zero (h.nonzero s)))).congr_deriv (h.push a 2 s _)

theorem three_link : Link l (three a l b V) (fun s => jac l b s * four a l b V s) := by
  have p := profile a l 3
  have u : Link l (V 1) (V 2) := dV 1
  have v : Link l (V 2) (V 3) := dV 2
  have r : Link l (V 3) (V 4) := dV 3
  have e := ac_change 2 l b
  have k := ac_const l 3
  refine ⟨p.ac.add ((((ac_pow h.ac 3).mul r.ac).sub
    (((k.mul e).mul (ac_pow h.ac 4)).mul v.ac)).add
      ((((k.mul (ac_pow e 2)).mul (ac_pow h.ac 5)).sub
        ((ac_change 3 l b).mul (ac_pow h.ac 4))).mul u.ac)),?_⟩
  filter_upwards [p.rate,u.rate,v.rate,r.rate] with s b₀ b₁ b₂ b₃
  exact (b₀.add (third_rule (h.dz s) (change_rule 2 l b s) (change_rule 3 l b s)
    b₁ b₂ b₃ (inv_ne_zero (h.nonzero s)))).congr_deriv (h.push a 3 s _)

end Shape
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Shape.one_link
#print axioms LengthGrowth.TwoEnds.Motion.Shape.two_link
#print axioms LengthGrowth.TwoEnds.Motion.Shape.three_link
