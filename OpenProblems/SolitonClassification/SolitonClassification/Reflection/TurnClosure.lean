import SolitonClassification.Reflection.AccumulatedTurn

/-! # Rational heading returns yield a closed unit-speed expander -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

open Phased

theorem rotates {n : ℕ} (h : spin (n*p.turn)=1) :
    Function.Periodic p.curve (n*p.length) ∧ Function.Periodic p.tangent (n*p.length) :=
  ⟨fun x => by rw [repeat_spin p.curve_step n,h,one_mul],
    fun x => by rw [repeat_spin p.tangent_step n,h,one_mul]⟩

def closed {n : ℕ} (i : 0<n) (h : spin (n*p.turn)=1) : ClosedUnitFrenetCurve where
  period := n*p.length
  period_pos := mul_pos (by exact_mod_cast i) p.length_pos
  x t := (p.curve t).re
  y t := (p.curve t).im
  tx t := (p.tangent t).re
  ty t := (p.tangent t).im
  k := p.k
  v := p.v
  w := p.acc
  dx t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (p.curve_d _)
  dy t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (p.curve_d _)
  dtx t := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (p.tangent_d _)).congr_deriv
    simp [Complex.mul_re,Complex.mul_im]
  dty t := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (p.tangent_d _)).congr_deriv
    simp [Complex.mul_re,Complex.mul_im]
  dk := p.k_d
  dv := p.v_deriv
  continuous_w := p.acc_c
  unit t := by
    have b : ‖p.tangent t‖=1 := p.length_one _
    have a := Complex.sq_norm (p.tangent t)
    rw [b,one_pow,Complex.normSq_apply] at a
    simpa only [pow_two] using a.symm
  periodic_x := (p.rotates h).1.comp Complex.re
  periodic_y := (p.rotates h).1.comp Complex.im
  periodic_tx := (p.rotates h).2.comp Complex.re
  periodic_ty := (p.rotates h).2.comp Complex.im
  periodic_k := p.k_step.nat_mul n
  periodic_v := p.v_step.nat_mul n

theorem equation {n : ℕ} (i : 0<n) (h : spin (n*p.turn)=1) (s : ℝ) :
    (p.closed i h).positionForce s= -(p.closed i h).normalSupport s := by
  rw [ClosedUnitFrenetCurve.positionForce_eq]
  exact p.dilation _

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.equation
