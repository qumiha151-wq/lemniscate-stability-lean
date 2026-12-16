import SolitonClassification.ArcRound
import SolitonClassification.ArcCompare

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {p : Signature} {m : Marked}

def maximumCount (M : ℝ) : ℕ := Jet.limit (width M) M

/-- Both zero sets are bounded uniformly on every normalized length band.
An endpoint of the parameter interval is counted even if it is a repeat. -/
theorem count (l : 0<p 0) (e : residualSq p=0) (n : ¬equilibrium p)
    {M : ℝ} (d : p 0≤M) :
    (stationary p).encard ≤ (↑(maximumCount M) : ℕ∞) ∧
    (inflections p).encard ≤ (↑(maximumCount M) : ℕ∞) := by
  obtain ⟨m,h,rfl⟩ := realizes l e
  have c := mt (equilibrium_iff h).mpr n
  have a := Marked.size_of_length h (fun u => (c u).elim) d
  have v : ¬∀ s, (derivativeJet a).f s=0 := mt flat_iff_v.mpr c
  have k : ¬∀ s, (curvatureJet a).f s=0 := by
    intro t
    exact c (fun s => (t s).trans (t 0).symm)
  unfold stationary inflections
  rw [from_anchor h]
  constructor
  · apply le_trans _ ((derivativeJet a).bounded_roots v M)
    exact encard_mono (fun _ r => ⟨⟨r.1.1,r.1.2.trans d⟩,r.2⟩)
  · apply le_trans _ ((curvatureJet a).bounded_roots k M)
    exact encard_mono (fun _ r => ⟨⟨r.1.1,r.1.2.trans d⟩,r.2⟩)

theorem finite_candidates (l : 0<p 0) (e : residualSq p=0) (n : ¬equilibrium p) :
    (stationary p).Finite ∧ (inflections p).Finite := by
  have r := count l e n (le_refl _)
  exact ⟨finite_of_encard_le_coe r.1,finite_of_encard_le_coe r.2⟩

/-- An analytic equation, an equilibrium test, and comparisons at a
bounded number of points, without moment or certificate quantifiers. -/
def Canonical (p : Signature) : Prop :=
  0<p 0 ∧ residualSq p=0 ∧
    (equilibrium p → p 1=0) ∧
    (¬equilibrium p → ∀ t∈stationary p, selected p t)

theorem canonical_iff (a : m.Anchored) :
    Canonical m.signature ↔ m.Standard := by
  constructor
  · rintro ⟨_,_,g,h⟩
    refine ⟨a,?_,fun c => g ((equilibrium_iff a).mpr c)⟩
    by_cases c : m.FlatBend
    · exact (intrinsic_circle a c).2
    · exact (select_iff a).mp (h (mt (equilibrium_iff a).mp c))
  · intro d
    exact ⟨m.curve.period_pos,from_anchor_closed a,
      fun e => d.reduced ((equilibrium_iff a).mp e),fun _ => (select_iff a).mpr d.top⟩

theorem classification (p : Signature) :
    Canonical p ↔ ∃! m : Marked, m.Standard ∧ m.signature=p := by
  constructor
  · intro d
    obtain ⟨m,h,rfl⟩ := realizes d.1 d.2.1
    exact ⟨m,⟨(canonical_iff h).mp d,rfl⟩,fun _ w => w.1.toAnchored.unique h w.2⟩
  · intro h
    obtain ⟨m,d,rfl⟩ := h.exists
    exact (canonical_iff d.toAnchored).mpr d

theorem same_domain (p : Signature) : Canonical p ↔ Admissible p :=
  (classification p).trans (admissible_iff_unique p).symm

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.count
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_candidates
#print axioms ClosedSimilarity.ShapeMoments.Shooting.classification
#print axioms ClosedSimilarity.ShapeMoments.Shooting.same_domain
