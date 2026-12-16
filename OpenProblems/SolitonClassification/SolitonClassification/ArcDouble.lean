import SolitonClassification.ArcIntersection

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {z : ℝ → ℂ} {a s t : ℝ} {u v : ℕ → ℝ}

theorem no_reflection (d : Regular z a) (b : ℝ) (h : ∀ x, z x=z (b+ -1*x)) :
    False := by
  have e : z=z ∘ label b (-1) := funext h
  have j := congrFun (label_deriv d b (-1)) (b/2)
  rw [←e,show label b (-1) (b/2)=b/2 by unfold label;ring] at j
  apply d.nonzero (b/2)
  push_cast at j
  linear_combination (norm:=ring) (1/2:ℂ)*j

theorem avoid_pair {X : Type*} {x : ℕ → X} (i : Function.Injective x) (p : X) :
    ∀ᶠ n in atTop, x n≠p := by
  by_cases h : ∃ n, x n=p
  · obtain ⟨n,rfl⟩ := h
    filter_upwards [eventually_gt_atTop n] with r hr
    exact fun e => hr.ne' (i e)
  · exact Eventually.of_forall fun n e => h ⟨n,e⟩

theorem eventual_repeat (d : Regular z a)
    (lu : Tendsto u atTop (𝓝 s)) (lv : Tendsto v atTop (𝓝 t))
    (eq : ∀ n, z (u n)=z (v n)) (i : Function.Injective (fun n => (u n,v n))) :
    ∀ᶠ n in atTop, Function.Periodic z (u n-v n) := by
  have j : z s=z t := tendsto_nhds_unique_of_eventuallyEq
    ((d.smooth.continuous.tendsto s).comp lu) ((d.smooth.continuous.tendsto t).comp lv)
    (Eventually.of_forall eq)
  obtain ⟨L,f,_,k⟩ := d.chart s
  have p : Tendsto v atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨lv,?_⟩
    filter_upwards [avoid_pair i (s,t),lu.eventually k] with n ne hn
    intro e
    have w : v n=t := e
    rw [eq n,w,←j,k.self_of_nhds] at hn
    exact ne (Prod.ext hn.symm w)
  obtain ⟨r,h,f⟩ := global_alignment d d lu p eq
  rw [div_self d.pos.ne',←abs_one] at h
  rcases abs_eq_abs.mp h with rfl|rfl
  · have g : Function.Periodic z (s-t) := by
      intro x
      rw [show x+(s-t)=s+1*(x-t) by ring]
      exact (f x).symm
    have l : Tendsto (fun n => s+1*(v n-t)) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x:=s)).add
        ((tendsto_const_nhds (x:=(1:ℝ))).mul (lv.sub_const t))
    filter_upwards [l.eventually k,lu.eventually k] with n h w
    rw [eq n,f (v n),h] at w
    rwa [←w,show s+1*(v n-t)-v n=s-t by ring]
  · exact (no_reflection d (s+t) (fun x => by
      rw [show s+t+ -1*x=s+ -1*(x-t) by ring]
      exact f x)).elim

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.no_reflection
#print axioms ClosedSimilarity.ShapeMoments.Shooting.eventual_repeat
