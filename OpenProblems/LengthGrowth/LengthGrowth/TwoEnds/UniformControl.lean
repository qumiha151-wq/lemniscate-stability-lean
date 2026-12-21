import LengthGrowth.TwoEnds.MovingStrip

/-! # Scale dependent Lipschitz estimates on moving strips -/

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

variable {x y : Sources}


open Chart
namespace Gauge

abbrev Surface (a : Profile) (η C : ℝ) := Strip a η C → Sources → ℝ → ℝ → ℝ
abbrev Budget (a : Profile) (η C : ℝ) := Strip a η C → ℝ → ℝ

def one : Budget a η C := fun _ _ => 1
def amp : Budget a η C := fun S _ => sizeAt S.R
def small : Budget a η C := fun S t => sizeAt S.R * exp (-η*t)
def square : Budget a η C := fun S t => small S t * small S t
def mixed : Budget a η C := fun S t => amp S t * small S t
def across (U : Budget a η C) : Budget a η C := fun S t => S.len t * U S t

def Cases (S : Strip a η C) (x y : Sources) (U : Budget a η C) (F : Surface a η C)
    (B : ℝ) :=
  ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 (S.len t), Pair (S.ratio x y) (B * U S t)
    (F S x t s) (F S y t s)

structure Control (U : Budget a η C) (F : Surface a η C) : Prop where
  cont : ∀ S x, S.In x → Continuous (Function.uncurry (F S x))
  bound : ∃ B : ℝ, 0 < B ∧ ∀ S x y, S.In x → S.In y → Cases S x y U F B

variable {F G : Surface a η C} {U V : Budget a η C}

namespace Control

theorem add (p : Control U F) (q : Control U G) :
    Control U (fun S x t s => F S x t s + G S x t s) := by
  obtain ⟨A,h,f⟩ := p.bound
  obtain ⟨B,k,g⟩ := q.bound
  refine ⟨fun S x hx => (p.cont S x hx).add (q.cont S x hx),A+B,by positivity,
    fun S x y hx hy t ht s hs => ?_⟩
  rw [add_mul]
  exact (f S x y hx hy t ht s hs).add (g S x y hx hy t ht s hs)

theorem neg (p : Control U F) : Control U (fun S x t s => -F S x t s) := by
  obtain ⟨A,h,f⟩ := p.bound
  exact ⟨fun S x hx => (p.cont S x hx).neg,A,h,
    fun S x y hx hy t ht s hs => (f S x y hx hy t ht s hs).neg⟩

theorem sub (p : Control U F) (q : Control U G) :
    Control U (fun S x t s => F S x t s - G S x t s) := by
  simp only [sub_eq_add_neg]
  exact p.add q.neg

theorem mul (p : Control U F) (q : Control V G) :
    Control (fun S t => U S t * V S t) (fun S x t s => F S x t s * G S x t s) := by
  obtain ⟨A,h,f⟩ := p.bound
  obtain ⟨B,k,g⟩ := q.bound
  refine ⟨fun S x hx => (p.cont S x hx).mul (q.cont S x hx),2*A*B,by positivity,
    fun S x y hx hy t ht s hs => ?_⟩
  rw [show 2*A*B*(U S t*V S t) = 2*(A*U S t)*(B*V S t) by ring]
  exact (f S x y hx hy t ht s hs).mul (g S x y hx hy t ht s hs)

end Control
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.add
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.mul
