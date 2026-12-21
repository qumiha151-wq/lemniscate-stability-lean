import LengthGrowth.TwoEnds.ArmOutput

/-! # Transmission of the first four traces and all-time low traces at the moving center -/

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

variable {m : ℝ}
abbrev PairFields := Fields × Fields

structure MatchFour (x y : Jet) : Prop where
  value : boundary x 0 = boundary y 0
  slope : boundary x 1 = -boundary y 1
  second : boundary x 2 = boundary y 2
  third : boundary x 3 = -boundary y 3

def Meet (Y : PairFields) : Prop :=
  ∀ᵐ t ∂half, MatchFour (sectionJet Y.1.1 t) (sectionJet Y.2.1 t)

structure Paired (l m w η : ℝ) (Y : PairFields) : Prop where
  right : ArmRegular l w η Y.1
  left : ArmRegular m w η Y.2
  center : Meet Y

def Follows (Y : Fields) (U : ℝ → LowJet) : Prop :=
  Continuous U ∧ ∀ᵐ t ∂half, ∀ i, U t i = Y.1 (lowIndex i) t

theorem extend_positive {X : Type} [TopologicalSpace X] [T2Space X]
    {f g : ℝ → X} (hf : Continuous f) (hg : Continuous g) (h : f =ᵐ[half] g) :
    EqOn f g (Ici 0) := by
  rw [← closure_Ioi]
  exact (Measure.eqOn_open_of_ae_eq (μ := volume) h isOpen_Ioi hf.continuousOn
    hg.continuousOn).closure hf hg

theorem at_origin_cont {u : ℝ → LowJet} (h : Continuous u) (i j : Fin 3) :
    Continuous (fun t => rep (u t i) (u t j) 0) :=
  (rep_cont 0 le_rfl).comp (((_root_.continuous_apply i).comp h).prodMk
    ((_root_.continuous_apply j).comp h))

theorem Meet.every {Y : PairFields} {f g : ℝ → LowJet}
    (h : Meet Y) (hf : Follows Y.1 f) (hg : Follows Y.2 g) {t : ℝ} (ht : 0 ≤ t) :
    MatchLow (f t) (g t) := by
  have k : ∀ᵐ s ∂half, MatchLow (f s) (g s) := by
    filter_upwards [h,hf.2,hg.2] with s hs he hy
    unfold MatchLow
    simp only [he,hy]
    exact ⟨hs.value,hs.slope⟩
  exact ⟨extend_positive (at_origin_cont hf.1 0 1) (at_origin_cont hg.1 0 1)
      (k.mono fun _ hx => hx.1) ht,
    extend_positive (at_origin_cont hf.1 1 2) (at_origin_cont hg.1 1 2).neg
      (k.mono fun _ hx => hx.2) ht⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Meet.every
