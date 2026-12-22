import Migration.Carrier.Macro.AdjointBlock

/-! # Sum the two components to obtain the physical adjoint equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

variable {w : Slot → Paths a b} {e : Bool} {t : Icc a b}

variable {U : Bool → Field a b} {D : Law a b d}

def term (D : Law a b d) (U : Bool → Field a b) (j e : Bool) (t : ℝ) : ℝ → ℂ :=
  block (D.leading e j) (D.B e j) (D.C e j) (U e) t

structure Tracks (D : Law a b d) (U : Bool → Field a b) (w : Slot → Paths a b)
    (t : Icc a b) : Prop where
  reads : ∀ e, Reads (U e) w e t
  deriv : ∀ j n, cf 0 ((U j).y t) n = -(adj D.matrix w (j,-n) t)
  mat : Transposed D.matrix w (adj D.matrix w)

theorem Tracks.coefficient (r : Tracks D U w t) (j : Bool) (n : ℤ) :
    cf 0 (term D U j false t) n + cf 0 (term D U j true t) n =
    adj D.matrix w (j,-n) t := by
  have z := (ContinuousMap.evalCLM ℂ (M:=ℂ) t).hasSum (r.mat (j,-n))
  have e := z.prod_fiberwise (g:=fun e => cf 0 (term D U j e t) n)
    (fun e => (r.reads e).block D j n)
  exact (tsum_bool _).symm.trans e.tsum_eq

theorem Tracks.equation (r : Tracks D U w t) (j : Bool) (x : ℝ) :
    (U j).y t x = -(term D U j false t x + term D U j true t x) := by
  let F := term D U j false t
  let G := term D U j true t
  have f : Continuous F := block_cont ..
  have g : Continuous G := block_cont ..
  have p : Cyclic F := block_period _ _ _ _ _
  have q : Cyclic G := block_period _ _ _ _ _
  have c : Continuous ((U j).y t) := (U j).cy.comp (continuous_const.prodMk continuous_id)
  have v : Continuous (fun x => F x + G x) := f.add g
  have u : Cyclic (fun x => (-1:ℂ)*(F x + G x)) := by
    intro z
    simp only [p z,q z]
  have h : (U j).y t = fun x => (-1:ℂ)*(F x + G x) := by
    apply unique_cf (cyclic_zero.mpr ((U j).py t)) c (cyclic_zero.mpr u) (continuous_const.mul v)
    intro n
    rw [r.deriv,cf_const_mul,cf_add 0 n f g,neg_one_mul]
    exact congrArg Neg.neg (r.coefficient j n).symm
  exact (congrFun h x).trans (neg_one_mul _)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Tracks.equation
