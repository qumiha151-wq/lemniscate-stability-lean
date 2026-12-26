import SolitonClassification.NearMinimum.SamePhaseEntry

/-! # Uniqueness of real closed profiles with a common signed count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

open Spiral.Frame
variable {C H M x z : ℝ} {φ : ℕ → ℕ} {Z : ℕ → Layer}
variable {R : ℕ → ℝ} {B L : ℝ}


variable {Q : ℕ → Profile} {y' u' j' d : ℕ → ℝ} {U V K θ θ' L' β : ℝ}

namespace Wing
variable (a : Wing P y e u σ S T N)
include a

theorem lifts :
    LiftSequence (launch (stars N) (family P y e u)) σ S
      (reach P y e u T) (phaseAt P y e u σ) := by
  obtain ⟨M,H,_,_,_,f⟩ := a.control
  exact ⟨a.long,M,H,f⟩

theorem entry (b : Wing Q y' e u' σ S' T' N)
    (h : Companion d (launch (stars N) (family P y e u))
      (launch (stars N) (family Q y' e u')) σ v) :
    Entry d (observed (stars N) (family P y e u) σ (gridAt P y e u σ S T))
      (observed (stars N) (family Q y' e u') σ (gridAt Q y' e u' σ S' T')) :=
  h.entry a.lifts b.lifts (edge ∘ stars N)

theorem global_control {z : Vector4} (g : Radial.Selected P Y W y i f v σ q u)
    (p : Tendsto (stars N) atTop atTop) (c : Calibrated (stars N) (family P y e u) σ z β) :
    Whole (stars N) (family P y e u) σ (gridAt P y e u σ S T) :=
  a.whole g p (c.ready a.lifts.active (zero_le_one.trans a.lifts.late))

end Wing

theorem closed_pair (a : Radial.Sheet P y u j σ τ q N)
    (c : Calibrated (stars N) (family P y 1 u) σ v β)
    (e : Calibrated (stars N) (family P y (-1) j) τ w β) :
    ∃ S H T, Wing P y 1 u σ S T N ∧ Wing P y (-1) j τ H T N ∧
      ClosedPair (stars N) (family P y 1 u) (family P y (-1) j) σ τ
        (gridAt P y 1 u σ S T) (gridAt P y (-1) j τ H T) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := a.cut
  obtain ⟨T,S,H,i,k,b,m⟩ := paired_wings h a.unit a.count
  exact ⟨S,H,T,i,k,i.global_control h.left b c,k.global_control h.right b e,m⟩

end Cubic

end

/-! ## Exclusion of the four-parameter response and uniqueness for a signed zero count -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage


variable {N : ℕ → ℕ}

variable {Q : ℕ → Profile} {y' u' j' d : ℕ → ℝ} {U V K θ θ' L L' : ℝ}

theorem Test.impossible (a : Sheet P y u j σ τ q N) (b : Sheet Q y' u' j' σ τ q N)
    (p : Test P Q y u j y' u' j' σ τ q N d U V K θ θ' L L') : False := by
  unfold Test at p
  obtain ⟨_,h,l,r⟩ := Cubic.calibrate p.plus
  obtain ⟨_,k,s,t⟩ := Cubic.calibrate p.minus
  obtain ⟨_,_,_,i,j,c⟩ := Cubic.closed_pair a l s
  obtain ⟨_,_,_,m,n,e⟩ := Cubic.closed_pair b r t
  exact Cubic.exclude p c e (i.entry m h) (j.entry n k)

/-- Once the signs of the two exits and the integer zero counts agree,
the two marked unit-generator sequences eventually agree exactly up to
a rotation and the shift of the arclength parameter. -/
theorem Sheet.unique (a : Sheet P y u j σ τ q N) (b : Sheet Q y' u' j' σ τ q N) :
    ∀ᶠ n in atTop, SameSeed (P n) (Q n) (y n) (y' n) ∧
      Congruent (P n) (Q n) (y n) (y' n) := by
  rcases a.alternative b with h|⟨φ,i,_,_,_,_,_,_,_,_,p⟩
  · exact h
  exact (p.impossible (a.sub i.tendsto_atTop) (b.sub i.tendsto_atTop)).elim

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Wing.entry
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Wing.global_control
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.closed_pair
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Test.impossible
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.unique
