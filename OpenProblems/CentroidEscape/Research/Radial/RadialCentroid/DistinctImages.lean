import RadialCentroid.CentroidVector

/-! # Distinctness modulo all similarities and the least period of each initial immersion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid

open CentroidEscape
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

open ShapeMoments.Shooting

def complexPoint (v : Plane) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

def trace (x : ℝ → Plane) : Set ℂ := range (fun s => complexPoint (x s))

theorem turn_eq (s : ℝ) : complexPoint (solution p 0 s) = -Complex.I * p.z.x.X s := by
  rw [initial]
  apply Complex.ext <;> simp [complexPoint,planePair]

theorem comparable : Related (range p.z.x.X) (trace (solution p 0)) := by
  refine ⟨false,-Complex.I,0,neg_ne_zero.mpr Complex.I_ne_zero,?_⟩
  rw [trace,← range_comp]
  congr 1
  funext s
  simp [turn_eq,sim,mirror]

theorem distinct (g : f.Different) :
    Pairwise (fun m n => ¬ Related (trace (solution (f.p m) 0)) (trace (solution (f.p n) 0))) := by
  intro m n h e
  exact g h (((comparable (f.p m)).trans e).trans (comparable (f.p n)).symm)

theorem least_period (l : ℝ) (h : 0 < l) (a : Function.Periodic (solution p 0) l) :
    p.length ≤ l := by
  apply p.primitive h
  intro s
  apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [← turn_eq,← turn_eq,a s]

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.comparable
#print axioms ClosedSimilarity.Limits.Ray.Centroid.distinct
#print axioms ClosedSimilarity.Limits.Ray.Centroid.least_period
