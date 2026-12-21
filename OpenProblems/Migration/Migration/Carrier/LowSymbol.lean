import Migration.Carrier.ColumnEstimate

/-! # Exact action of the first three low frequency terms, before taking the projection -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal
variable {z : ℂ}

def secondTime (j w : ℂ) : Fields := (0,j/drift,0,0,w)

def low (h j w : ℂ) := Scale.column (h/drift) + secondTime j w

def slowOp (e : ℝ) (z a h j w : ℂ) :=
  w - (clockFactor:ℂ) * rateD z a ((e:ℂ)*h) j

def symbol (e x : ℝ) (z a h j w : ℂ) := transverse x (weight z * slowOp e z a h j w)

theorem frozen_low (u : z ≠ 0) (x : ℝ) (j w : ℂ) :
    jac x (frozen z) (secondTime j w) =
      transverse x (weight z * (w-(clockFactor:ℂ)*phaseRate z j)) := by
  rw [secondTime,frozen_jac u]
  simp only [zero_div,Complex.zero_im,Complex.zero_re,mul_zero,sub_zero,add_zero]
  rw [mul_sub,mul_left_comm (weight z) (clockFactor:ℂ),rate_eq u,clockFactor,Complex.ofReal_div]
  congr 2
  rw [div_right_comm,map_div₀,Complex.conj_ofReal]
  ring

theorem lower_id (e : ℝ) (z a h j w : ℂ) :
    ((e:ℂ)*(((3*stress:ℝ):ℂ)*linearPhase z a (h/drift) 0 0)) +
      (w-(clockFactor:ℂ)*phaseRate z j) = slowOp e z a h j w := by
  simp only [slowOp,linearPhase,rateD,clockFactor,Complex.ofReal_div,map_mul,map_div₀,
    Complex.conj_ofReal,phaseRate,map_zero,zero_div]
  ring

theorem leading (u : z ≠ 0) (x e : ℝ) (a h j w : ℂ) :
    e * Scale.principalZ z a (h/drift) x + jac x (frozen z) (secondTime j w) =
      symbol e x z a h j w := by
  rw [frozen_low u,Scale.principalZ,← transverse_scale,mul_left_comm (e:ℂ),
    symbol,← lower_id,mul_add]
  simp only [transverse,mul_add,Complex.add_im]

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.frozen_low
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lower_id
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.leading
