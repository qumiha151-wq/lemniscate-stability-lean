import LengthGrowth.TwoEnds.LocalTrace

/-! # The reference equation depends only on the field on the moving interval -/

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

def lowField (Y : Fin 5 → Forcing) (t : ℝ) : LowJet := fun i => Y (lowIndex i) t

theorem central_defect (M : ArmModel a) (hl : 5 ≤ l) (hw : 0 ≤ a.w) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, (core (lengthAt l a.w t) x : ℂ) *
        M.T (lowField (P.space p u) t) x =
      (core (lengthAt l a.w t) x : ℂ) * M.perturb (p t) x := by
  have hL (t) := hl.trans (length_min hw l t)
  filter_upwards [P.central_part p u (fun t => by linarith [hL t])] with t e
  have k := perturb_local M (x := lowField (P.space p u) t) (y := lowJet (p t).val)
    (show 1 ≤ lengthAt l a.w t / 5 by linarith [hL t]) (by
      filter_upwards [e] with r hr
      exact fun i h => hr (lowIndex i) h)
  filter_upwards [k] with x hx
  rcases le_total x (lengthAt l a.w t / 5) with b|b
  · rw [hx b]
    rfl
  · rw [core_zero (by linarith [hL t]) b,Complex.ofReal_zero,zero_mul,zero_mul]

def ArmReference (M : ArmModel a) (l : ℝ) (g : Forcing) (Y : Fields) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt l a.w t →
    (Y.2 t x - (applyJet (-a.w) (fun i => Y.1 i t x) +
      (core (lengthAt l a.w t) x : ℂ) * M.T (lowField Y.1 t) x)).re = (g t x).re

theorem side_reference {g : Forcing} (hl : 5 ≤ l) (hw : 0 ≤ a.w)
    (h : SideEquation M P p q u v g) :
    ArmReference M l g (P.fields p q u v) := by
  filter_upwards [ae_all_iff.mpr (P.space_eq p u),P.time_eq p q u v,central_defect P p u M hl hw,
    SideEquation.local_identity P p q u v h] with t j r e f
  filter_upwards [ae_all_iff.mpr j,r,e,f] with x hx ht he hq d
  change (P.time p q u v t x - (applyJet (-a.w) (fun i => P.space p u i t x) +
    (core (lengthAt l a.w t) x : ℂ) * M.T (lowField (P.space p u) t) x)).re = _
  rw [ht d,he,funext (fun i => hx i d)]
  exact hq d

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.central_defect
#print axioms LengthGrowth.TwoEnds.side_reference
