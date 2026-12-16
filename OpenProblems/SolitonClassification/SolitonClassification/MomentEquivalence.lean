import SolitonClassification.MomentSimilarFlow
import SolitonClassification.MomentTrace

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

variable {c : ClosedUnitFrenetCurve} {X Y : Position}

theorem nontrivial (c : ClosedUnitFrenetCurve) : (Set.range (pos c)).Nontrivial := by
  obtain ⟨s,h⟩ := distinct c
  exact ⟨_,Set.mem_range_self s,_,Set.mem_range_self 0,h⟩

theorem Expands.early (f : Expands c X Y) : Early X Y := by
  obtain ⟨a,b,o,_,g⟩ := f
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  let w := fun n => factor a b (t n)
  have p (n) : 0<t n := by unfold t;positivity
  refine ⟨t,p,tendsto_one_div_add_atTop_nhds_zero_nat,Set.range (pos c),w,
    fun n => o-w n*o,compact_image c,nontrivial c,fun n => ?_⟩
  obtain ⟨φ,d,_,_,e⟩ := g (t n) (p n).le
  have r (s) : position X Y (t n) s=hom (w n) (o-w n*o) (pos c (φ s)) := by
    rw [e,hom]
    unfold w
    ring
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,Set.mem_range_self (φ s),(r s).symm⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := d.surjective s
    exact ⟨x,r x⟩

def SelfSimilar (c : ClosedUnitFrenetCurve) :=
  ∃ X Y : Position, Flow c X Y ∧ Expands c X Y

def Recurs (c : ClosedUnitFrenetCurve) :=
  ∃ X Y : Position, Flow c X Y ∧ Early X Y

theorem marked_flow (m : Marked) : SelfSimilar m.curve := by
  obtain ⟨l⟩ := place m
  exact ⟨l.flowX,l.flowY,l.evolution,l.expands⟩

theorem solves_self (g : Solves c) : SelfSimilar c := by
  obtain ⟨a,b,u,v,h⟩ := g
  exact marked_flow ⟨c,a,b,u,v,h⟩

theorem self_recurs (g : SelfSimilar c) : Recurs c := by
  obtain ⟨X,Y,h,w⟩ := g
  exact ⟨X,Y,h,w.early⟩

theorem recurs_solves (g : Recurs c) : Solves c := by
  obtain ⟨X,Y,h,w⟩ := g
  exact h.fits w

/-- At the level of initial curves, recurrence of unlabelled images
at positive times tending to zero, the affine normal law, and an
actual smooth expanding and rotating flow are equivalent. -/
theorem three_criteria (c : ClosedUnitFrenetCurve) :
    (SelfSimilar c ↔ Recurs c) ∧ (Recurs c ↔ Solves c) ∧ (Solves c ↔ SelfSimilar c) :=
  ⟨⟨self_recurs,solves_self ∘ recurs_solves⟩,
    ⟨recurs_solves,self_recurs ∘ solves_self⟩,⟨solves_self,recurs_solves ∘ self_recurs⟩⟩

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.Expands.early
#print axioms ClosedSimilarity.ShapeMoments.Images.marked_flow
#print axioms ClosedSimilarity.ShapeMoments.Images.three_criteria
