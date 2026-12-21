import LengthGrowth.TwoEnds.JetDifferences

/-! # Closure of quantitative weighted load estimates under addition -/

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


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

abbrev LoadsOn (a : Profile) (η C : ℝ) := Strip a η C → Sources → Forcing

structure Gain (m : ℕ) (f : LoadsOn a η C) : Prop where
  zero : ∀ S, f S 0 = 0
  real : ∀ S x, S.In x → Edge.realLoad (f S x) = f S x
  bound : ∃ B : ℝ, 0 < B ∧ ∀ S x y, S.In x → S.In y →
    ‖f S x - f S y‖ ≤ B * S.R^m * radius S.R * ‖x-y‖

namespace Gain
variable {m : ℕ} {f g : LoadsOn a η C}

theorem add (p : Gain m f) (q : Gain m g) : Gain m (fun S x => f S x + g S x) := by
  obtain ⟨A,a,u⟩ := p.bound
  obtain ⟨B,b,v⟩ := q.bound
  refine ⟨fun S => by rw [p.zero,q.zero,zero_add],
    fun S x hx => by rw [map_add,p.real S x hx,q.real S x hx],
    A+B,by positivity,fun S x y hx hy => ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (u S x y hx hy) (v S x y hx hy)).trans_eq (by ring))

theorem enlarge (p : Gain m f) {n : ℕ} (k : m ≤ n) : Gain n f := by
  obtain ⟨A,r,u⟩ := p.bound
  refine ⟨p.zero,p.real,A,r,fun S x y hx hy => (u S x y hx hy).trans ?_⟩
  have i := radius_pos S.R
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [S.long] : 1 ≤ S.R) k) r.le)
      i.le) (norm_nonneg _)

theorem small (p : Gain m f) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Strip a η C, S.R = R → SmallMap R (f S) := by
  obtain ⟨B,_,e⟩ := p.bound
  filter_upwards [absorb_power B m (by norm_num : (0:ℝ) < 1/2)] with R v
  rintro S rfl
  refine ⟨by rw [p.zero,norm_zero]; exact div_nonneg (radius_pos _).le (by norm_num),
    fun x y hx hy => ?_⟩
  exact (e S x y hx hy).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end Gain
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Gain.add
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Gain.enlarge
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Gain.small
