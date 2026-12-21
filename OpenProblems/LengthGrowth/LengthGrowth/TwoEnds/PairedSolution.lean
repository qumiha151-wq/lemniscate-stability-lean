import LengthGrowth.TwoEnds.PhysicalLaw

/-! # The simultaneous right inverse, bounds, and initial matching for physical data -/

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


open Cut
variable {M : ArmModel a}

structure RealPair (g : Loads) : Prop where
  right : realLoad g.1 = g.1
  left : realLoad g.2 = g.2

structure Solves (a : Profile) (l m η : ℝ) (g : Loads) (Y : PairFields) : Prop where
  regular : Paired l m a.w η Y
  right : ArmEquality a l g.1 Y.1
  left : ArmEquality a m g.2 Y.2

theorem MovingInverse.solves {C : ℝ} (R : MovingInverse l m a.w η C (TruncatedLaw a l m))
    {g : Loads} (k : RealPair g) : Solves a l m η g (R.S g) :=
  ⟨R.regular g,(R.equation g).1.equality (R.regular g).right k.right,
    (R.equation g).2.equality (R.regular g).left k.left⟩

/-- The inverse is real linear on the full forcing space. Its equation
holds as an equality of complex representatives on all real data. -/
theorem paired_inverse (h : Matching.Front a) {σ : ℝ} (p : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ η < min (1/8) (σ * a.w / 2) ∧
    ∃ N C : ℝ, 5 ≤ N ∧ 0 ≤ C ∧ ∀ l m, N ≤ l → N ≤ m →
      ∃ S : Loads →L[ℝ] PairFields, ‖S‖ ≤ C ∧
        ∀ g, RealPair g → Solves a l m η g (S g) ∧ PairBound (S g) (C * ‖g‖) ∧
          ∃ f k, Follows (S g).1 f ∧ Follows (S g).2 k ∧
            (∀ t, 0 ≤ t → MatchLow (f t) (k t)) ∧ ∀ t, ‖(f t,k t)‖ ≤ C * ‖g‖ := by
  obtain ⟨η,b,u,N,C,n,c,r⟩ := physical_weight h p
  refine ⟨η,b,u,N,C,n,c,fun l m hl hm => ?_⟩
  obtain ⟨R⟩ := r l m hl hm
  exact ⟨R.S,R.norm c,fun g k => ⟨R.solves k,R.bound g,R.traces g⟩⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.MovingInverse.solves
#print axioms LengthGrowth.TwoEnds.paired_inverse
