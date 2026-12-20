import SolitonClassification.Ray.PureRigidity
import SolitonClassification.Reflection.StressHomogeneity

/-! # Similar unlabelled images of normalized pure trips have the same peak stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open ShapeMoments.Shooting
open Selected.Family.Reflection

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem profile_position : p.profile.X = p.z.x.X := by
  funext s
  exact Complex.re_add_im _

theorem similar_peaks {L' q' c' : ℝ} (b : Trip L' q' c')
    (v : Related (Set.range p.z.x.X) (Set.range b.z.x.X)) : b.profile.H = p.profile.H := by
  rw [← p.profile_position,← b.profile_position] at v
  obtain ⟨j,s,r,u,k⟩ := (Images.rates p.profile b.profile).mp v
  have d : RateChange p.z.x b.z.x r s (ShapeMoments.Shooting.sign j) :=
    ⟨by cases j <;> norm_num [ShapeMoments.Shooting.sign],u,k⟩
  obtain ⟨t,w⟩ : ∃ t, b.z.x.k t ≠ 0 := by
    by_contra! m
    exact b.varies ⟨0,m⟩
  rw [Images.scale k u,d.rigid w,one_mul]

end Trip

namespace Series

variable {L q c : ℝ} (f : Series L q c)

def Different := Pairwise fun m n =>
  ¬Related (Set.range (f.p m).z.x.X) (Set.range (f.p n).z.x.X)

include f in
theorem separate : ∃ g : Series L q c, g.Different ∧ StrictMono (fun n => (g.p n).profile.H) := by
  obtain ⟨φ,i,a⟩ := strictMono_subseq_of_tendsto_atTop f.large_H
  let g : Series L q c := ⟨f.p ∘ φ,f.grows.comp i.tendsto_atTop⟩
  refine ⟨g,?_,a⟩
  intro m n h v
  exact h (a.injective ((g.p m).similar_peaks (g.p n) v).symm)

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.similar_peaks
#print axioms ClosedSimilarity.Limits.Ray.Series.separate
