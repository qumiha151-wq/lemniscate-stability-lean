import LengthGrowth.TwoEnds.UnitSection

/-! # A single boundary primitive for the linear and cubic high derivatives -/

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

open Grid Arc
namespace Green
variable {P : Panel} {F : Frame} {ξ ε h p q r y c b z j κ : ℝ}

def flux (κ h p q r c b : ℝ) :=
  -(r*c) - κ*q*b + κ^2*p*c + κ^3*h*b - 5/2*h^2*p*c

def low (κ h p g c b : ℝ) :=
  (-κ^4*h + 2*h*p^2 - 1/2*h^5 + 1/2*h + g*p)*c - 5/2*κ*h^2*p*b

def top (κ h p q y c b : ℝ) :=
  Differential.generator h p q y 0 * c - low κ h p 0 c b

variable {H U Q R W C₁ B₁ : ℝ → ℝ}

theorem flux_rule (κ : ℝ)
    (d₀ : HasDerivAt H (j * U s) s) (d₁ : HasDerivAt U (j * Q s) s)
    (d₂ : HasDerivAt Q (j * R s) s) (d₃ : HasDerivAt R (j * W s) s)
    (dc : HasDerivAt C₁ (-κ*j*B₁ s) s) (db : HasDerivAt B₁ (κ*j*C₁ s) s) :
    HasDerivAt (fun u => flux κ (H u) (U u) (Q u) (R u) (C₁ u) (B₁ u))
      (j * top κ (H s) (U s) (Q s) (W s) (C₁ s) (B₁ s)) s := by
  apply (((((d₃.mul dc).neg.sub ((d₂.const_mul κ).mul db)).add
    ((d₁.const_mul (κ^2)).mul dc)).add ((d₀.const_mul (κ^3)).mul db)).sub
      ((((d₀.pow 2).const_mul (5/2)).mul d₁).mul dc)).congr_deriv
  simp only [top,low,Differential.generator,Pi.mul_apply,Pi.pow_apply]
  ring

theorem flux_ac (κ : ℝ) {J : ℝ → ℝ}
    (h : Tower 1 J H U Q R W)
    (dc : AbsolutelyContinuousOnInterval C₁ 0 1) (db : AbsolutelyContinuousOnInterval B₁ 0 1) :
    AbsolutelyContinuousOnInterval
      (fun u => flux κ (H u) (U u) (Q u) (R u) (C₁ u) (B₁ u)) 0 1 := by
  have r := ((ac_const 1 (-1)).mul (h.three.ac.mul dc))
  have k : AbsolutelyContinuousOnInterval (fun u => -(R u * C₁ u)) 0 1 := by
    simpa only [Pi.mul_def,neg_one_mul] using r
  exact ((((k.sub (((ac_const 1 κ).mul h.two.ac).mul db)).add
    (((ac_const 1 (κ^2)).mul h.one.ac).mul dc)).add
      (((ac_const 1 (κ^3)).mul h.zero.ac).mul db)).sub
        ((((ac_const 1 (5/2)).mul (ac_pow h.zero.ac 2)).mul h.one.ac).mul dc))

end Green
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Green.flux_rule
#print axioms LengthGrowth.TwoEnds.Motion.Green.flux_ac
