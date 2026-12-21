import LengthGrowth.TwoEnds.WindowValues

/-! # Cancellation of the reflected drift and the free central residual -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {M : ArmModel a}
variable (P : SideWindows l a.w) (p : Time Free) (q : Time H) (u : Time E) (v : Time H)

theorem free_action (M : ArmModel a) :
    Reads (diff M.onArm p q) (fun t x => q t x -
      (applyJet (-a.w) (piece p t x) + M.perturb (p t) x)) := by
  filter_upwards [diff_action M.onArm p q] with t e
  have k : M.onArm (p t) = farJet a.w (p t).val + M.perturb (p t) := rfl
  filter_upwards [e,Lp.coeFn_add (farJet a.w (p t).val) (M.perturb (p t)),
    farJet_ae (p t).val a.w] with x u v z
  rw [u,k,v,Pi.add_apply,z,applyJet]
  simp [piece,sub_eq_add_neg]

theorem window_identity (M : ArmModel a) :
    Within (lengthAt l a.w) (sideLead M P p q u v + P.error M.perturb (p,u))
      (fun t x =>
        let A := lengthAt l a.w t
        let y := A-x
        pastedRate A a.w x (piece p t x) (piece u t y) (q t x) (v t y) -
          (applyJet (-a.w) (pastedJet A x (piece p t x) (piece u t y)) +
             (core A x : ℂ) * M.perturb (p t) x)) := by
  let L := lengthAt l a.w
  have h : Reads (diff evenA u v) (fun t x => v t x - applyJet 0 (piece u t x)) :=
    right_action u v
  have b := (within_read (read_product P.d.win (free_action p q M)) L).add
    (within_mirror (read_product P.d.win h) P.R)
  have d := (within_read (P.inner.formula p) L).add (within_mirror (P.outer.formula u) P.R)
  have z := d.add (within_read (movingGap_ae M.perturb P.gap p) L)
  filter_upwards [b.add z] with t ht
  filter_upwards [ht] with x hx k
  rw [symbol]
  exact hx k

theorem SideEquation.local_identity {g : Forcing} (h : SideEquation M P p q u v g) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt l a.w t →
      let A := lengthAt l a.w t
      let y := A-x
      (pastedRate A a.w x (piece p t x) (piece u t y) (q t x) (v t y) -
        (applyJet (-a.w) (pastedJet A x (piece p t x) (piece u t y)) +
          (core A x : ℂ) * M.perturb (p t) x)).re = (g t x).re :=
  (window_identity P p q u v M).observe_eq P.R h

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.free_action
#print axioms LengthGrowth.TwoEnds.window_identity
#print axioms LengthGrowth.TwoEnds.SideEquation.local_identity
