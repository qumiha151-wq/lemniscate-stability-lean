import SolitonClassification.ArcIntersection

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {z w : ℝ → ℂ} {a L : ℝ}

theorem closed_cover (K : ℝ → Set ℝ) (c : ∀ i, IsClosed (K i))
    (F : Finset ℝ) {U : Set ℝ} (u : IsOpen U) (n : U.Nonempty)
    (g : ∀ x∈U, ∃ i∈F, x∈K i) :
    ∃ i, ∃ x∈U, ∀ᶠ y in 𝓝 x, y∈K i := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,h⟩ := n
    obtain ⟨i,r,_⟩ := g x h
    exact (Finset.notMem_empty _ r).elim
  | @insert i F _ ih =>
    by_cases b : U ⊆ K i
    · obtain ⟨x,h⟩ := n
      exact ⟨i,x,h,Filter.mem_of_superset (u.mem_nhds h) b⟩
    obtain ⟨x,h,k⟩ := Set.not_subset.mp b
    have v : IsOpen (U ∩ (K i)ᶜ) := u.inter (c _).isOpen_compl
    obtain ⟨j,y,p,q⟩ := ih v ⟨x,h,k⟩ (by
      intro z hz
      obtain ⟨l,e,f⟩ := g z hz.1
      rcases Finset.mem_insert.mp e with rfl|e
      · exact (hz.2 f).elim
      exact ⟨l,e,f⟩)
    exact ⟨j,y,p.1,q⟩

theorem patch (d : Regular z a) (s : ℝ) :
    ∃ (r : ℝ) (f : ℂ → ℝ), 0<r ∧ ∀ x∈closedBall s r,
      AnalyticAt ℝ f (z x) ∧ f (z x)=x := by
  obtain ⟨B,g,c,l⟩ := d.chart s
  let f := g ∘ B
  have k : AnalyticAt ℝ f (z s) := (c.comp _ B.contDiff.contDiffAt).analyticAt
  have j : ∀ᶠ x in 𝓝 s, AnalyticAt ℝ f (z x) ∧ f (z x)=x :=
    ((d.smooth.continuous.tendsto _).eventually k.eventually_analyticAt).and l
  obtain ⟨ε,h,b⟩ := Metric.eventually_nhds_iff_ball.mp j
  exact ⟨ε/2,f,half_pos h,fun x hx => b x (closedBall_subset_ball (half_lt_self h) hx)⟩

theorem branch (d : Regular z a) (p : Function.Periodic z L) (l : 0<L)
    (e : Continuous w) (h : Set.range w ⊆ Set.range z)
    {U : Set ℝ} (u : IsOpen U) (n : U.Nonempty) :
    ∃ x∈U, ∃ f : ℂ → ℝ, AnalyticAt ℝ f (w x) ∧ w =ᶠ[𝓝 x] z ∘ (f ∘ w) := by
  choose r f hr g using patch d
  obtain ⟨F,b⟩ := (isCompact_Icc (a:=0) (b:=L)).elim_finite_subcover
    (fun s => ball s (r s)) (fun _ => isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  let K := fun i => w ⁻¹' (z '' closedBall i (r i))
  have c : ∀ i, IsClosed (K i) := fun i =>
    ((isCompact_closedBall _ _).image d.smooth.continuous).isClosed.preimage e
  obtain ⟨i,x,j,k⟩ := closed_cover K c F u n (by
    intro t _
    obtain ⟨s,a,eq⟩ := compact_parameters p l (h (Set.mem_range_self t))
    obtain ⟨i,hi,t'⟩ := Set.mem_iUnion₂.mp (b a)
    exact ⟨i,hi,s,ball_subset_closedBall t',eq⟩)
  have m : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ (f i) (w y) ∧ w y=z (f i (w y)) := by
    filter_upwards [k] with y hy
    obtain ⟨s,hs,b⟩ := hy
    rw [←b,(g i s hs).2]
    exact ⟨(g i s hs).1,rfl⟩
  exact ⟨x,j,f i,m.self_of_nhds.1,m.mono fun _ y => y.2⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.closed_cover
#print axioms ClosedSimilarity.ShapeMoments.Shooting.patch
#print axioms ClosedSimilarity.ShapeMoments.Shooting.branch
