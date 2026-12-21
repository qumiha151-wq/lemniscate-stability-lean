import LengthGrowth.TwoEnds.ControlJacobian

/-! # Difference estimates for all powers of the inverse coordinate derivative -/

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

variable {F G : Surface a η C} {U V : Budget a η C}

theorem Control.congr (p : Control U F) (e : ∀ S x, S.In x → ∀ t s, F S x t s = G S x t s) :
    Control U G := by
  obtain ⟨A,h,f⟩ := p.bound
  refine ⟨fun S x hx => (p.cont S x hx).congr (fun z => e S x hx z.1 z.2),A,h,
    fun S x y hx hy t ht s hs => ?_⟩
  rw [← e S x hx,← e S y hy]
  exact f S x y hx hy t ht s hs

theorem gap (a : Profile) (k : 0 < η) (c : 1 ≤ C) :
    Control amp (fun (S : Strip a η C) x t s => 1-(jac (S.len t) (S.P.move x t) s)⁻¹) := by
  refine ((change a k c (by decide : 1 ≤ 4)).right (reciprocal a k c)).congr ?_
  intro S x hx t s
  have h : jac (S.len t) (S.P.move x t) s ≠ 0 :=
    ((by norm_num : (0:ℝ) < 1/2).trans_le (S.jacobian hx t s)).ne'
  rw [jac] at h ⊢
  field_simp
  ring

theorem gap_power (a : Profile) (k : 0 < η) (c : 1 ≤ C) (m : ℕ) :
    Control amp (fun (S : Strip a η C) x t s => 1-(jac (S.len t) (S.P.move x t) s)⁻¹ ^ m) := by
  induction m with
  | zero =>
    refine ((gap a k c).times 0).congr ?_
    intros
    simp
  | succ m ih =>
    refine ((gap a k c).add (ih.right (reciprocal a k c))).congr ?_
    intros
    rw [pow_succ]
    ring

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.gap
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.gap_power
