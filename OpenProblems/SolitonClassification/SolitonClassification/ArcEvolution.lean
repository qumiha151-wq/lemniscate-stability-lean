import SolitonClassification.ArcWhole

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def evolve (b : B) (x : E) (t : ℝ) : E :=
  (exists_reach (global (b,x,t))).choose

theorem reached (b : B) (x : E) (t : ℝ) :
    Reach b x t (evolve b x t) :=
  (exists_reach (global (b,x,t))).choose_spec

theorem evolution : ContDiff ℝ ω (fun p : Data => evolve p.1 p.2.1 p.2.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨g,h,r⟩ := global p
  apply h.congr_of_eventuallyEq
  exact r.mono fun q hq => (reached _ _ _).unique hq

theorem start (b : B) (x : E) : evolve b x 0=x :=
  (reached b x 0).unique (trivial_reach b x)

theorem advance (b : B) (x : E) (s t : ℝ) :
    evolve b x (s+t)=evolve b (evolve b x s) t :=
  (reached _ _ _).unique ((reached b x s).trans (reached _ _ t))

theorem speed (b : B) (x : E) (s : ℝ) :
    speedSq (evolve b x s)=speedSq x := by
  obtain ⟨f,a,g,u⟩ := reached b x s
  rw [←g,←a]
  exact u.speed

theorem start_rate (b : B) (x : E) : HasDerivAt (evolve b x) (F b x) 0 := by
  obtain ⟨f,a,_,h⟩ := reached b x 1
  have same : EqOn (evolve b x) f (Icc 0 1) := by
    intro t ht
    rw [←uIcc_of_le zero_le_one] at ht
    exact (reached b x t).unique ⟨f,a,rfl,h.sub left_mem_uIcc ht⟩
  have w : HasDerivWithinAt (evolve b x) (F b x) (Icc 0 1) 0 := by
    have r := h 0 left_mem_uIcc
    rw [a] at r
    exact r.hasDerivWithinAt.congr (fun _ p => same p) ((start b x).trans a.symm)
  have d : ContDiff ℝ ω (evolve b x) :=
    evolution.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have c := ((d.differentiable (by simp)) 0).hasDerivAt
  exact c.congr_deriv ((uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one)).eq_deriv _
    c.hasDerivWithinAt w)

theorem flow_rate (b : B) (x : E) (s : ℝ) :
    HasDerivAt (evolve b x) (F b (evolve b x s)) s := by
  have h := start_rate b (evolve b x s)
  rw [←sub_self s] at h
  have r := h.scomp (h:=fun r => r-s) s ((hasDerivAt_id' s).sub_const s)
  simp only [one_smul,Function.comp_def,←advance,add_sub_cancel] at r
  exact r

theorem sole {b : B} {f : ℝ → E} (d : ∀ s, HasDerivAt f (F b (f s)) s) :
    evolve b (f 0)=f := by
  funext t
  exact (reached _ _ _).unique ⟨f,rfl,rfl,fun s _ => d s⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.evolution
#print axioms ClosedSimilarity.ShapeMoments.Shooting.advance
#print axioms ClosedSimilarity.ShapeMoments.Shooting.flow_rate
#print axioms ClosedSimilarity.ShapeMoments.Shooting.sole
