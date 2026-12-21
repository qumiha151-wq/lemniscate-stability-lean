import LengthGrowth.TwoEnds.SideIdentity

/-! # The five spatial entries and the time derivative at fixed outward distance -/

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
variable (P : SideWindows l w) (p : Time Free) (q : Time H) (u : Time E) (v : Time H)

namespace SideWindows

def space (i : Fin 5) : Forcing :=
  P.b.T i p + (-1:ℂ)^i.val • P.R.T (P.e.T i u)

def time : Forcing :=
  localRate P.d p q + P.R.T (localRate P.d u v + (w:ℂ) • P.e.T 1 u)

def fields : Fields := (P.space p u,P.time p q u v)

theorem space_eq (i : Fin 5) :
    Within (lengthAt l w) (P.space p u i)
      (fun t x => pastedJet (lengthAt l w t) x (piece p t x)
        (piece u t (lengthAt l w t-x)) i) := by
  have h : Reads (P.b.T i p) (fun t x => cutJet (lengthAt l w t) x (piece p t x) i) :=
    P.b.formula i p
  have k : Reads (P.e.T i u) (fun t y => cutJet (lengthAt l w t) y (piece u t y) i) :=
    P.e.formula i u
  filter_upwards [h.add ((k.reflect P.R).mul ((-1:ℂ)^i.val))] with t ht
  filter_upwards [ht] with x hx e
  rw [if_pos e] at hx
  exact hx

theorem time_eq :
    Within (lengthAt l w) (P.time p q u v)
      (fun t x => pastedRate (lengthAt l w t) w x (piece p t x)
        (piece u t (lengthAt l w t-x)) (q t x) (v t (lengthAt l w t-x))) := by
  have k : Reads (P.e.T 1 u) (fun t y => cutJet (lengthAt l w t) y (piece u t y) 1) :=
    P.e.formula 1 u
  have e := (within_read (rate_reads P.d p q) (lengthAt l w)).add
    (within_mirror ((rate_reads P.d u v).add (k.mul (w:ℂ))) P.R)
  filter_upwards [e] with t ht
  filter_upwards [ht] with x hx j
  rw [time,hx j,pastedRate]
  ring

theorem central_part (hL : ∀ t, 1 ≤ lengthAt l w t) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, ∀ i, x ≤ lengthAt l w t / 5 →
      P.space p u i t x = (p t).val i x := by
  filter_upwards [ae_all_iff.mpr (P.space_eq p u)] with t ht
  apply ae_all_iff.mpr
  intro i
  filter_upwards [ht i] with x hx b
  rw [hx (by linarith [hL t]),pastedJet_left (hL t) b]
  rfl

end SideWindows

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.SideWindows.space_eq
#print axioms LengthGrowth.TwoEnds.SideWindows.time_eq
#print axioms LengthGrowth.TwoEnds.SideWindows.central_part
