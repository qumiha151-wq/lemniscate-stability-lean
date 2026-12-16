import SolitonClassification.ArcFinite
import SolitonClassification.ArcCompose

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

theorem tube (b : B) (R t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ closedBall (0:E) R, Good (b,y,t-s) := by
  apply (isCompact_closedBall (0:E) R).eventually_forall_of_forall_eventually
    (P:=fun s y => Good (b,y,t-s))
  intro y _
  have c : Continuous (fun p : ℝ × E => (b,p.2,t-p.1)) := by fun_prop
  apply (c.tendsto (t,y)).eventually
  apply good_open.mem_nhds
  simpa only [sub_self,mem_ofPred_eq] using at_zero b y

theorem exists_reach {p : Data} (h : Good p) :
    ∃ y, Reach p.1 p.2.1 p.2.2 y := by
  obtain ⟨g,_,v⟩ := h
  exact ⟨g p,v.self_of_nhds⟩

theorem complete (b : B) (x : E) : IsClosed {t | Good (b,x,t)} := by
  apply isClosed_of_closure_subset
  intro t ht
  obtain ⟨R,r⟩ := bounded b x (|t|+1)
  have m : ∀ᶠ s in 𝓝 t, |s| < |t|+1 :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds (by linarith : |t| < |t|+1))
  obtain ⟨s,h,d,a⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
    (m.and (tube b R t))).exists
  obtain ⟨y,v⟩ := exists_reach h
  have e := r s d.le y v
  exact continue_at h v (a y (by simpa [mem_closedBall] using e))

/-- Joint analytic dependence at every finite arclength, with no
periodicity, smallness, unit-speed or sign hypothesis on any data. -/
theorem global (p : Data) : Good p := by
  rcases p with ⟨b,x,t⟩
  have op : IsOpen {s | Good (b,x,s)} := good_open.preimage
    (show Continuous (fun s : ℝ => (b,x,s)) by fun_prop)
  have eq := (show IsClopen {s | Good (b,x,s)} from ⟨complete b x,op⟩).eq_univ
    ⟨0,at_zero b x⟩
  exact show t∈{s | Good (b,x,s)} by rw [eq];trivial

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.tube
#print axioms ClosedSimilarity.ShapeMoments.Shooting.complete
#print axioms ClosedSimilarity.ShapeMoments.Shooting.global
