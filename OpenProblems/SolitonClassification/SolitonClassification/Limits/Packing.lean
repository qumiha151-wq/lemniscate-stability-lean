import SolitonClassification.Limits.ReachLipschitz

/-! # A finite interval packing estimate, with endpoint losses explicit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem pack_windows (K : Finset ℝ) {L U : ℝ} {f g : ℝ → ℝ} (l : L≤U)
    (cap : ∀ x∈K, L≤f x ∧ f x≤g x ∧ g x≤U)
    (ord : ∀ x∈K, ∀ y∈K, x<y → g x≤f y) :
    ∑ x∈K, (g x-f x) ≤ U-L := by
  induction K using Finset.induction_on_min generalizing L with
  | empty => simpa using sub_nonneg.mpr l
  | insert x K next ih =>
    have m : x∉K := fun h => (next x h).false
    have i := Finset.mem_insert_self x K
    have j := cap x i
    have t := ih j.2.2 (fun y hy =>
      ⟨ord x i y (Finset.mem_insert_of_mem hy) (next y hy),
      (cap y (Finset.mem_insert_of_mem hy)).2⟩)
      (fun r hr u hu => ord r (Finset.mem_insert_of_mem hr) u (Finset.mem_insert_of_mem hu))
    rw [Finset.sum_insert m]
    linarith [j.1]

/-- Also counts a traversal whose only contact with the interval is at an endpoint. -/
def meeting (Y W : ℝ → ℂ) (s t : ℝ) :=
  {c | c∈centers Y W ∧ s≤rightEnd W c ∧ leftEnd W c≤t}

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem sum_durations (l : s≤t) (K : Finset ℝ) (m : ∀ x∈K, x∈meeting Y W s t) :
    2*(∑ x∈K, halfSpan W x) ≤ t-s+4*halfTime := by
  have k : s-2*halfTime≤t+2*halfTime := by linarith [half_pos]
  have d := pack_windows K (f:=leftEnd W) (g:=rightEnd W) k
  have h (x) (i : x∈K) : s-2*halfTime ≤ leftEnd W x ∧ leftEnd W x ≤ rightEnd W x ∧
      rightEnd W x ≤ t+2*halfTime := by
    obtain ⟨j,p,r⟩ := m x i
    unfold rightEnd leftEnd at *
    have u := a.short x
    have v := positive j
    exact ⟨by linarith,by linarith,by linarith⟩
  have w := d h (fun _ i _ j => a.ordered (m _ i).1 (m _ j).1)
  have e (x) : rightEnd W x-leftEnd W x=2*halfSpan W x := by unfold leftEnd rightEnd;ring
  simp only [e,←Finset.mul_sum] at w
  linarith

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.pack_windows
#print axioms ClosedSimilarity.Limits.Chain.sum_durations
