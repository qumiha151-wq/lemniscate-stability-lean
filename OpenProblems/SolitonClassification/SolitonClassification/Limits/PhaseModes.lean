import SolitonClassification.Limits.PhaseTrajectory

/-! # Only four scalar periodic primitives are needed for the averaged motion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def modes (z : State) (u v d e j : ℝ) :=
  triple (A z*u+B z*v-Y z*(X z*d+Y z*e)/W z)
    (B z*u-A z*v+X z*(X z*d+Y z*e)/W z)
    (-X z*j-Y z*d)

theorem modes_d {x u' v' d' e' j' : ℝ} {u v d e j : ℝ → ℝ}
    (a : HasDerivAt u u' x) (b : HasDerivAt v v' x) (c : HasDerivAt d d' x)
    (g : HasDerivAt e e' x) (h : HasDerivAt j j' x) (z : State) :
    HasDerivAt (fun s => modes z (u s) (v s) (d s) (e s) (j s))
      (modes z u' v' d' e' j') x := by
  have k := (c.const_mul (X z)).add (g.const_mul (Y z))
  exact (((a.const_mul (A z)).add (b.const_mul (B z))).sub
    ((k.const_mul (Y z)).div_const (W z))).prodMk
      ((((a.const_mul (B z)).sub (b.const_mul (A z))).add
        ((k.const_mul (X z)).div_const (W z))).prodMk
        (((h.const_mul (-X z)).sub (c.const_mul (Y z))).prodMk
          ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_const x (0:ℝ)))))

theorem modes_diff (z : State) (m v : ℝ) :
    (√(W z))⁻¹ • modes z (m^2-γ) v (m^2*v) (m^4-1/3) (v^2-2/3) =
      field 0 m v z-mean z := by
  simp only [field,speed,zero_mul,zero_div,sub_zero,mean,←smul_sub]
  congr 1
  simp only [modes,triple,raw,load,Prod.mk_sub_mk,sub_zero]
  ext <;> ring

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.modes_diff
