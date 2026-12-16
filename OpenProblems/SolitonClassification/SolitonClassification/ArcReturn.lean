import SolitonClassification.ArcEvolution
import SolitonClassification.MomentSignature

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def coeff (p : Signature) : B
  | .len => p 0
  | .dil => 1
  | .rot => p 1
  | .dx => p 3
  | .dy => p 4

def initial (p : Signature) : E
  | .tx => 1
  | .k => p 2
  | _ => 0

def route (p : Signature) : ℝ → E := evolve (coeff p) (initial p)
def residualSq (p : Signature) : ℝ :=
  ∑ i : Slot, (route p (p 0) i - initial p i)^2

theorem coeff_analytic : ContDiff ℝ ω coeff := by
  apply contDiff_pi.mpr
  intro i
  cases i <;> simp only [coeff] <;> fun_prop

theorem initial_analytic : ContDiff ℝ ω initial := by
  apply contDiff_pi.mpr
  intro i
  cases i <;> simp only [initial] <;> fun_prop

theorem route_analytic : ContDiff ℝ ω (fun p : Signature × ℝ => route p.1 p.2) :=
  evolution.comp ((coeff_analytic.comp contDiff_fst).prodMk
    ((initial_analytic.comp contDiff_fst).prodMk contDiff_snd))

theorem residual_analytic : AnalyticOnNhd ℝ residualSq univ := by
  have c : ContDiff ℝ ω (fun p : Signature => route p (p 0)) :=
    route_analytic.comp (contDiff_id.prodMk (contDiff_apply ℝ ℝ 0))
  have h : ContDiff ℝ ω residualSq := by
    unfold residualSq
    apply ContDiff.sum
    intro i _
    exact ((contDiff_pi.mp c i).sub (contDiff_pi.mp initial_analytic i)).pow 2
  exact fun x _ => (h.contDiffAt (x:=x)).analyticAt

theorem route_zero (p : Signature) : route p 0=initial p := start _ _
theorem route_unit (p : Signature) (s : ℝ) : speedSq (route p s)=1 := by
  rw [route,speed]
  change (1:ℝ)^2 + 0^2=1
  norm_num

theorem return_iff (p : Signature) :
    residualSq p=0 ↔ route p (p 0)=initial p := by
  unfold residualSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [funext_iff,sub_eq_zero]

theorem periodic_iff (p : Signature) :
    residualSq p=0 ↔ Function.Periodic (route p) (p 0) := by
  rw [return_iff]
  refine ⟨fun h t => ?_,fun h => ?_⟩
  · rw [add_comm]
    unfold route at h ⊢
    rw [advance,h]
  · simpa only [zero_add,route_zero] using h 0

theorem route_rate (p : Signature) (s : ℝ) :
    HasDerivAt (route p) (F (coeff p) (route p s)) s := flow_rate _ _ _

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.residual_analytic
#print axioms ClosedSimilarity.ShapeMoments.Shooting.periodic_iff
#print axioms ClosedSimilarity.ShapeMoments.Shooting.route_rate
