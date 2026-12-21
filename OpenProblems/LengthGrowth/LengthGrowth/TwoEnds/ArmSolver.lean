import LengthGrowth.TwoEnds.SharedCenter

/-! # The low traces match for every time, and the outer chart has zero initial data -/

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

variable (M : ArmModel a) (c : Chart (farL a.w + J) η) (b : Chart (farEven a.w + K) η)

def MatchLow (x y : LowJet) : Prop :=
  rep (x 0) (x 1) 0 = rep (y 0) (y 1) 0 ∧ rep (x 1) (x 2) 0 = -rep (y 1) (y 2) 0

theorem low_match {o e : LowJet} (d : rep (o 0) (o 1) 0 = 0)
    (f : rep (e 1) (e 2) 0 = 0) : MatchLow (o+e) (-o+e) := by
  have p : boundary (fillLow o) 0 = 0 := d
  have q : boundary (fillLow e) 1 = 0 := f
  rw [add_comm,add_comm (-o),← sub_eq_add_neg]
  change boundary (fillLow e + fillLow o) 0 = boundary (fillLow e - fillLow o) 0 ∧
    boundary (fillLow e + fillLow o) 1 = -boundary (fillLow e - fillLow o) 1
  simp only [tag_add,tag_sub,p,q,add_zero,sub_zero,zero_add,zero_sub,neg_neg,and_self]

theorem shared_match (g : Loads) (t : ℝ) :
    MatchLow (sharedTrace c b t g) (sharedTrace c b t g.swap) := by
  change MatchLow (c.U t (halfDifference g) + b.U t (halfTotal g))
    (c.U t (halfDifference g.swap) + b.U t (halfTotal g.swap))
  rw [(swapped_inputs g).1,(swapped_inputs g).2,map_neg]
  exact low_match ((c.trace _).odd_zero t) ((b.trace _).even_zero t)

/-- Swapping the input pair gives the solution on the other arm. -/
structure ArmSolver {a : Profile} (M : ArmModel a) (η : ℝ) where
  P : Loads →L[ℝ] Time Free
  Q : Loads →L[ℝ] Time H
  U : ℝ → Loads →L[ℝ] LowJet
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖U t‖ ≤ C
  response : ∀ g, Response M.onArm η (realLoad g.1) (P g) (Q g)
  trace : ∀ g, LowTrace (P g) (fun t => U t g)
  boundary : ∀ g, ∀ᵐ t ∂volume, Transmits (P g t).val (P g.swap t).val
  matchLow : ∀ g t, MatchLow (U t g) (U t g.swap)

def armSolver (m : CenterPair a J K) : ArmSolver M η where
  P := sharedSpace c b
  Q := sharedRate c b
  U := sharedTrace c b
  bound := shared_trace_bound c b
  response := shared_response M c b m
  trace := shared_trace c b
  boundary := shared_boundary c b
  matchLow := shared_match c b

theorem arm_solvers (h : Matching.Front a) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ Nonempty (ArmSolver M η) ∧
      ∃ r : Chart evenA η, ∀ t, t ≤ 0 → r.U t = 0 := by
  obtain ⟨J,K,p⟩ := center_pair h
  obtain ⟨η,i,j,k,⟨d⟩,⟨v⟩,r,t⟩ := p.charts e
  exact ⟨η,i,j,k,⟨armSolver M d v p⟩,r,t⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.shared_match
#print axioms LengthGrowth.TwoEnds.armSolver
#print axioms LengthGrowth.TwoEnds.arm_solvers
