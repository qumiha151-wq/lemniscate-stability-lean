import Migration.StationaryMaterialTriangle
import Migration.EscapingHulls
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

noncomputable section
open Set Metric Complex
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.SpiralMaterial

def inStationaryBoxes (a b c : ℂ) : Prop :=
  (-1/100≤a.re ∧ a.re≤4/100) ∧ (-127/100≤a.im ∧ a.im≤ -122/100) ∧
  (-528/100≤b.re ∧ b.re≤ -523/100) ∧ (41/100≤b.im ∧ b.im≤46/100) ∧
  (553/100≤c.re ∧ c.re≤558/100) ∧ (18/100≤c.im ∧ c.im≤23/100)

/-- Deleting any one of the labels puts the other two in a common
strict half-plane through the centre, with displayed directions. -/
theorem pair_half_planes {a b c : ℂ} (boxes : inStationaryBoxes a b c) :
    (0 < -a.re-a.im ∧ 0 < -b.re-b.im) ∧
    (0<a.re-a.im ∧ 0<c.re-c.im) ∧ (0<b.im ∧ 0<c.im) := by
  obtain ⟨x,y,w,z,r,s⟩:=boxes
  constructor
  · exact ⟨by linarith [x.2,y.2],by linarith [w.2,z.2]⟩
  constructor
  · exact ⟨by linarith [x.1,y.2],by linarith [r.1,s.2]⟩
  · exact ⟨by linarith [z.1],by linarith [s.1]⟩

theorem disk_of_three_stationary_boxes {a b c : ℂ} (boxes : inStationaryBoxes a b c) :
    closedBall (0:ℂ) (3/20) ⊆ convexHull ℝ {a,b,c} := by
  intro z hz
  have r : ‖z‖≤3/20 := by simpa using hz
  have xr:=abs_le.mp ((abs_re_le_norm z).trans r)
  have yr:=abs_le.mp ((abs_im_le_norm z).trans r)
  obtain ⟨ax,ay,bx,by',cx,cy⟩:=boxes
  obtain ⟨u,v,w,up,vp,wp,sum,x,y⟩:=stationary_boxes_contain_square (x:=z.re) (y:=z.im)
    ax ay bx by' cx cy (by simpa only [neg_div] using xr) (by simpa only [neg_div] using yr)
  let f : Fin 3→ℂ := ![a,b,c]
  let coeff : Fin 3→ℝ := ![u,v,w]
  have incl (i : Fin 3) (_ : i∈(Finset.univ : Finset (Fin 3))) : f i∈convexHull ℝ ({a,b,c}:Set ℂ) := by
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [f]
  have weights (i : Fin 3) (_ : i∈(Finset.univ : Finset (Fin 3))) : 0≤coeff i := by
    fin_cases i
    · exact up.le
    · exact vp.le
    · exact wp.le
  have total : ∑i,coeff i=1 := by simpa [coeff,Fin.sum_univ_three] using sum
  have convex:= (convex_convexHull ℝ ({a,b,c}:Set ℂ)).sum_mem weights total incl
  have point : ∑i,coeff i • f i=z := by
    apply Complex.ext
    · simpa [coeff,f,Fin.sum_univ_three] using x
    · simpa [coeff,f,Fin.sum_univ_three] using y
  rwa [point] at convex

theorem three_material_labels_never_separate {a b c : ℂ} (boxes : inStationaryBoxes a b c)
    (v w : ℂ) : ¬SimilarityHull.separated
      (SimilarityHull.directSimilarity 0 v '' ({a,b,c}:Set ℂ))
      (SimilarityHull.directSimilarity 0 w '' ({a,b,c}:Set ℂ)) := by
  have origin : (0:ℂ)∈convexHull ℝ ({a,b,c}:Set ℂ) :=
    disk_of_three_stationary_boxes boxes (by norm_num)
  exact SimilarityHull.not_separated_of_common_hull (SimilarityHull.center_mem_direct_hull origin v)
    (SimilarityHull.center_mem_direct_hull origin w)

end MigrationGeometry.SpiralMaterial
#print axioms MigrationGeometry.SpiralMaterial.three_material_labels_never_separate

