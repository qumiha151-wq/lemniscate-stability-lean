import LengthGrowth.TwoEnds.CoupledBlock

/-! # Initial-value evaluation of the two-arm solver as a bounded real linear map -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

abbrev Paths := LowJet × LowJet

def starts : Paths →L[ℝ] Data :=
  ((pick 0).restrictScalars ℝ).prodMap ((pick 0).restrictScalars ℝ)

theorem starts_bound (u : Paths) : ‖starts u‖ ≤ ‖u‖ := by
  change ‖(u.1 0,u.2 0)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (norm_le_pi_norm u.1 0) (norm_le_pi_norm u.2 0)

structure Traces (S : Loads →L[ℝ] PairFields) (C : ℝ) where
  U : ℝ → Loads →L[ℝ] Paths
  bound : ∀ t, ‖U t‖ ≤ C
  right : ∀ g, Follows (S g).1 (fun t => (U t g).1)
  left : ∀ g, Follows (S g).2 (fun t => (U t g).2)

theorem traces (R : MovingInverse l m w η C P) (hc : 0 ≤ C) :
    Nonempty (Traces R.S C) := by
  let F := (ContinuousLinearMap.fst ℝ Fields Fields).comp R.S
  let G := (ContinuousLinearMap.snd ℝ Fields Fields).comp R.S
  obtain ⟨U,b,p⟩ := linear_traces hc F (fun g => (R.bound g).1)
  obtain ⟨V,c,q⟩ := linear_traces hc G (fun g => (R.bound g).2)
  refine ⟨fun t => (U t).prod (V t),?_,p,q⟩
  intro t
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro g
  rw [Prod.norm_def]
  exact max_le ((U t).le_of_opNorm_le (b t) g) ((V t).le_of_opNorm_le (c t) g)

variable {S : Loads →L[ℝ] PairFields}

def Traces.initial (T : Traces S C) := starts.comp (T.U 0)

theorem Traces.initial_bound (T : Traces S C) (hc : 0 ≤ C) : ‖T.initial‖ ≤ C :=
  T.initial.opNorm_le_bound hc fun g =>
    (starts_bound (T.U 0 g)).trans ((T.U 0).le_of_opNorm_le (T.bound 0) g)

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.traces
#print axioms LengthGrowth.TwoEnds.Closing.Traces.initial_bound
