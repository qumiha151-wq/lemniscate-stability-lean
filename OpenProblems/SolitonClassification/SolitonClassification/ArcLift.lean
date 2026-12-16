import SolitonClassification.ArcIntegral

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def F (b : B) : E → E := field (1/2:ℝ) b
def constantH (r : ℝ) : H := r • (1:H)
def flat (x : E) : P := fun i => constantH (x i)
def lifted (b : B) (z : P) : P :=
  field (constantH (1/2)) (fun j => constantH (b j)) z

def sweep (b : B) (z : P) : P := fun i => J (lifted b z i)
def sample (s : ℝ) (z : P) : E := fun i => extendLine (z i) s

theorem analytic_F : ContDiff ℝ ω (fun p : B × E => F p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  cases i <;> simp only [F,field,last] <;> fun_prop

theorem analytic_flat : ContDiff ℝ ω flat := by
  apply contDiff_pi.mpr
  intro i
  unfold flat constantH
  fun_prop

theorem analytic_sweep : ContDiff ℝ ω (fun p : B × P => sweep p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  apply J.contDiff.comp
  cases i <;> simp only [lifted,field,last,constantH] <;> fun_prop

theorem analytic_sample (s : ℝ) : ContDiff ℝ ω (sample s) := by
  apply contDiff_pi.mpr
  intro i
  exact (ContinuousMap.evalCLM ℝ (M:=ℝ) (clip s)).contDiff.comp (contDiff_apply ℝ H i)

theorem constant_value (r s : ℝ) : constantH r (clip s)=r := by
  simp [constantH]

theorem sample_lifted (s : ℝ) (b : B) (z : P) :
    sample s (lifted b z) = F b (sample s z) := by
  funext i
  cases i <;> simp [sample,lifted,F,extendLine,field,last,constant_value]

theorem solved_start {b : B} {x : E} {r : ℝ} {z : P}
    (h : z = flat x + r • sweep b z) : sample 0 z=x := by
  rw [h]
  funext i
  simp [sample,extendLine,flat,sweep,constant_value,J_zero]

theorem solved_deriv {b : B} {x : E} {r : ℝ} {z : P}
    (h : z = flat x + r • sweep b z) {s : ℝ} (hs : s∈Ioo (-2:ℝ) 2) :
    HasDerivAt (fun t => sample t z) (r • F b (sample s z)) s := by
  rw [←sample_lifted]
  apply hasDerivAt_pi.mpr
  intro i
  have g : (fun t => sample t z i) =
      fun t => x i+r*extendLine (J (lifted b z i)) t := by
    funext t
    conv_lhs => rw [h]
    simp [sample,extendLine,flat,sweep,constant_value]
  rw [g]
  exact ((J_rate (lifted b z i) hs).const_mul r).const_add (x i)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.analytic_sweep
#print axioms ClosedSimilarity.ShapeMoments.Shooting.analytic_sample
#print axioms ClosedSimilarity.ShapeMoments.Shooting.solved_deriv
