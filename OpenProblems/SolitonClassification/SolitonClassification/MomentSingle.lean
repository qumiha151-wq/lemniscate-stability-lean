import SolitonClassification.MomentCeiling

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {M : ℚ} {a : Signature} {m : Marked}

def acceptedAt (M : ℚ) (a : Signature) (S : Set Row) : Prop :=
  BallTests (ceiling M) (constraints (ceiling M) S) project a

def boundedCode (M : ℚ) (a : Signature) : Prop :=
  a 0 ≤ (M:ℝ) ∧ Criteria (acceptedAt M a) a

theorem Criteria.mono {P Q : Set Row → Prop} (d : Criteria P a)
    (h : ∀ S, P S → Q S) : Criteria Q a := by
  obtain ⟨u,v,w,c⟩ := d
  refine ⟨h _ u,fun n => (v n).imp fun _ => h _,fun n => (w n).imp fun _ => h _,?_⟩
  exact c.imp_right fun e => e.imp fun _ z => z.imp fun _ => h _

theorem cap_positive (p : 0<M) : 0<ceiling M := by
  rw [←Rat.cast_pos (K:=ℝ),cast_ceiling]
  exact ceiling_pos (Rat.cast_pos.mpr p)

theorem accepts (h : m.Anchored) (c : m.Reduced) (l : m.curve.period≤(M:ℝ)) (S : Set Row)
    (d : Meets m S) : acceptedAt M m.signature S := by
  have a : 0<M := Rat.cast_pos.mp (m.curve.period_pos.trans_le l)
  have e := Marked.prescribed h c l
  apply (ball_tests_iff (cap_positive a)).mpr
  refine ⟨m.coordinates,⟨e.1,?_⟩,observation m⟩
  rintro p ((u|u)|u)
  · exact e.2 p u
  · exact (pinned m).mpr h p u
  · exact d p u

/-- One prescribed rational radius for all tests. Only an upper bound
for the normalized length is needed, independently of the pitch and
of all other geometric data. -/
theorem bounded_iff (p : 0<M) (a : Signature) :
    boundedCode M a ↔ a 0≤(M:ℝ) ∧ Admissible a := by
  refine and_congr_right fun l => ?_
  constructor
  · exact fun d => d.mono (fun _ h => ⟨_,cap_positive p,h⟩)
  · intro d
    obtain ⟨m,⟨h,rfl⟩,_⟩ := (admissible_iff_unique a).mp d
    apply Criteria.mono ((admissible_iff m.signature).mp d)
    intro S v
    exact accepts h.toAnchored h.reduced l S ((same_test h.toAnchored S).mp v)

theorem bounded_unique (p : 0<M) (a : Signature) :
    boundedCode M a ↔ a 0≤(M:ℝ) ∧
      ∃! m : Marked, m.Standard ∧ m.signature=a := by
  rw [bounded_iff p,admissible_iff_unique]

/-- Exhaustion by integer lengths, with the same analytic estimate
for every member of the exhaustion. -/
theorem all_lengths (a : Signature) :
    Admissible a ↔ ∃ n : ℕ, boundedCode (n+1) a := by
  constructor
  · intro h
    obtain ⟨n,u⟩ := exists_nat_gt (a 0)
    refine ⟨n,(bounded_iff (by positivity) a).mpr ⟨?_,h⟩⟩
    push_cast
    linarith
  · rintro ⟨n,h⟩
    exact ((bounded_iff (by positivity) a).mp h).2

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.accepts
#print axioms ClosedSimilarity.ShapeMoments.bounded_iff
#print axioms ClosedSimilarity.ShapeMoments.bounded_unique
#print axioms ClosedSimilarity.ShapeMoments.all_lengths
