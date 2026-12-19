import SolitonClassification.Limits.CycleRepeat

/-! # A genuine closed unit Frenet curve whenever the accumulated spin equals one -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem rotates {n : ℕ} (h : spin (n*r.turn)=1) :
    Function.Periodic r.curve (n*r.length) ∧ Function.Periodic r.tangent (n*r.length) :=
  ⟨fun x => by rw [repeat_spin r.curve_step n,h,one_mul],
    fun x => by rw [repeat_spin r.tangent_step n,h,one_mul]⟩

def closed {n : ℕ} (i : 0<n) (h : spin (n*r.turn)=1) : ClosedUnitFrenetCurve where
  period := n*r.length
  period_pos := mul_pos (by exact_mod_cast i) r.length_pos
  x t := (r.curve t).re
  y t := (r.curve t).im
  tx t := (r.tangent t).re
  ty t := (r.tangent t).im
  k := r.k
  v := r.v
  w := r.acc
  dx t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (r.curve_d _)
  dy t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (r.curve_d _)
  dtx t := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (r.tangent_d _)).congr_deriv
    simp [Complex.mul_re,Complex.mul_im]
  dty t := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (r.tangent_d _)).congr_deriv
    simp [Complex.mul_re,Complex.mul_im]
  dk := r.k_d
  dv := r.v_d
  continuous_w := r.acc_c
  unit t := by
    have b : ‖r.tangent t‖=1 := r.unit _
    have a := Complex.sq_norm (r.tangent t)
    rw [b,one_pow,Complex.normSq_apply] at a
    simpa only [pow_two] using a.symm
  periodic_x := (r.rotates h).1.comp Complex.re
  periodic_y := (r.rotates h).1.comp Complex.im
  periodic_tx := (r.rotates h).2.comp Complex.re
  periodic_ty := (r.rotates h).2.comp Complex.im
  periodic_k := r.k_step.nat_mul n
  periodic_v := r.v_step.nat_mul n

theorem equation {n : ℕ} (i : 0<n) (h : spin (n*r.turn)=1) (s : ℝ) :
    (r.closed i h).positionForce s= -(r.closed i h).normalSupport s := by
  rw [ClosedUnitFrenetCurve.positionForce_eq]
  exact r.dilation _

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.equation
