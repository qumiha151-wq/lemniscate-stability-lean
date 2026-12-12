import LengthGrowth.ActualFlow.RotatingCertificate
import LengthGrowth.ActualFlow.ShortFlux
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
open Set Filter Topology
open scoped NNReal

namespace LengthGrowth.RotatingFront

/-- A material label is indexed first by initial arclength, then by log time. -/
structure LabelFlow (a : Profile) where
  σ : ℝ → ℝ → ℝ
  initial : ∀ s, σ s 0 = s
  deriv : ∀ s t, HasDerivAt (σ s) (-a.G (σ s t)) t
  unique : ∀ s (u : ℝ → ℝ), u 0 = s → (∀ t, HasDerivAt u (-a.G (u t)) t) → u = σ s

namespace LabelFlow

variable {a : Profile} (f : LabelFlow a)

theorem compose (s t u : ℝ) : f.σ (f.σ s t) u = f.σ s (t+u) := by
  have eq : (fun x => f.σ s (t+x)) = f.σ (f.σ s t) := by
    apply f.unique
    · rw [add_zero]
    intro x
    have dh : HasDerivAt (fun y : ℝ => t+y) 1 x := (hasDerivAt_id' x).const_add t
    simpa only [Function.comp_def,mul_one] using (f.deriv s (t+x)).comp x dh
  exact (congrFun eq u).symm

theorem inverse (s t : ℝ) : f.σ (f.σ s t) (-t) = s := by
  rw [f.compose,add_neg_cancel,f.initial]

theorem surjective (t : ℝ) : Function.Surjective (fun s => f.σ s t) := by
  intro y
  refine ⟨f.σ y (-t),?_⟩
  change f.σ (f.σ y (-t)) t = y
  rw [f.compose,neg_add_cancel,f.initial]

theorem strictMono (t : ℝ) : StrictMono (fun s => f.σ s t) := by
  intro x y hxy
  by_contra! h
  have cont (s : ℝ) : Continuous (f.σ s) :=
    continuous_iff_continuousAt.mpr fun u => (f.deriv s u).continuousAt
  obtain ⟨u,hu⟩ := intermediate_value_univ₂ (a:=0) (b:=t) (cont x) (cont y)
    (by rw [f.initial,f.initial]; exact hxy.le) h
  apply hxy.ne
  rw [← f.inverse x u,hu,f.inverse]

end LabelFlow

namespace Matching.Front
variable {a : Profile}

/-- Reflection reduces the global bound to a compact interval and one end. -/
private theorem bound_of_limit {u : ℝ → ℝ} {c : ℝ} (cu : Continuous u)
    (sym : ∀ s, ‖u (-s)‖ = ‖u s‖) (lim : Tendsto u atTop (𝓝 c)) :
    ∃ C : ℝ≥0, ∀ s, ‖u s‖ ≤ (C:ℝ) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (lim.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖)))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn cu.continuousOn
  have nn : 0 ≤ max (‖c‖+1) B := le_trans (by positivity) (le_max_left _ _)
  refine ⟨⟨max (‖c‖+1) B,nn⟩,?_⟩
  have pos (s : ℝ) (hs : 0 ≤ s) : ‖u s‖ ≤ max (‖c‖+1) B := by
    rcases le_total s R with h|h
    · exact (hB s ⟨hs,h⟩).trans (le_max_right _ _)
    exact (hR s h).le.trans (le_max_left _ _)
  intro s
  rcases le_total 0 s with h|h
  · exact pos s h
  rw [← sym]
  exact pos _ (neg_nonneg.mpr h)

/-- Both the material velocity and its spatial derivative are bounded. -/
theorem label_bounds (h : Front a) :
    ∃ L K : ℝ≥0, (∀ s, ‖-a.G s‖ ≤ (L:ℝ)) ∧ LipschitzWith K (fun s => -a.G s) := by
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have cF : Continuous a.F := continuous_iff_continuousAt.mpr fun x => (a.dF x).continuousAt
  have cG : Continuous a.G := continuous_iff_continuousAt.mpr fun x => (a.dG x).continuousAt
  obtain ⟨L,hL⟩ := bound_of_limit cG (fun x => by rw [(h.parity x).2.2.2,norm_neg])
    h.limits.2.2.2
  have lim : Tendsto (fun x => 1/2 - a.k x * a.F x) atTop (𝓝 (1/2 - 1 * (1/2))) :=
    tendsto_const_nhds.sub (h.limits.1.mul h.limits.2.2.1)
  obtain ⟨K,hK⟩ := bound_of_limit (continuous_const.sub (ck.mul cF))
    (fun x => by simp only [Pi.sub_apply,Pi.mul_apply,(h.parity x).1,
      (h.parity x).2.2.1,neg_mul_neg]) lim
  refine ⟨L,K,fun s => by rw [norm_neg]; exact hL s,?_⟩
  apply lipschitzWith_of_nnnorm_deriv_le (fun s => (a.dG s).neg.differentiableAt)
  intro s
  rw [(a.dG s).neg.deriv,nnnorm_neg]
  exact hK s

/-- Each finite symmetric time interval admits a solution. The Lipschitz
constant need not be small, since Picard iteration allows a contracting iterate. -/
private theorem segment {b : ℝ → ℝ} {L K : ℝ≥0}
    (bd : ∀ s, ‖b s‖ ≤ (L:ℝ)) (lip : LipschitzWith K b) (s T : ℝ) (hT : 0 < T) :
    ∃ u : ℝ → ℝ, u 0 = s ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt u (b (u t)) t := by
  let τ : Icc (-T) T := ⟨0,neg_nonpos.mpr hT.le,hT.le⟩
  let R : ℝ≥0 := ⟨(L:ℝ)*T,by positivity⟩
  have hf : IsPicardLindelof (fun _ => b) τ s R 0 L K := by
    refine ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ x _ => bd x,?_⟩
    simp [τ,R]
    exact le_rfl
  obtain ⟨u,hu,du⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨u,hu,fun t ht => (du t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

/-- Take the diagonal of solutions on larger intervals. At each time this
agrees locally with one fixed solution by uniqueness on overlaps. -/
private theorem global_solution {b : ℝ → ℝ} {L K : ℝ≥0}
    (bd : ∀ s, ‖b s‖ ≤ (L:ℝ)) (lip : LipschitzWith K b) (s : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = s ∧ ∀ t, HasDerivAt u (b (u t)) t := by
  let R (x : ℝ) := |x| + 1
  have pos (x : ℝ) : 0 < R x := by unfold R; positivity
  have mid (x : ℝ) : (0:ℝ) ∈ Ioo (-R x) (R x) := ⟨neg_lt_zero.mpr (pos x),pos x⟩
  have own (x : ℝ) : x ∈ Ioo (-R x) (R x) := abs_lt.mp (lt_add_one _)
  choose u init du using fun t => segment bd lip s (R t) (pos t)
  refine ⟨fun t => u t t,init 0,?_⟩
  intro t
  have eq : (fun x => u x x) =ᶠ[𝓝 t] u t := by
    filter_upwards [Ioo_mem_nhds (own t).1 (own t).2] with x hx
    let l := max (-R x) (-R t)
    let r := min (R x) (R t)
    have mem (y : ℝ) : y ∈ Ioo l r ↔ y ∈ Ioo (-R x) (R x) ∧ y ∈ Ioo (-R t) (R t) := by
      simp only [mem_Ioo,l,r,max_lt_iff,lt_min_iff]
      tauto
    exact ODE_solution_unique_of_mem_Ioo (v:=fun _ => b) (s:=fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) ((mem 0).2 ⟨mid x,mid t⟩)
      (f:=u x) (g:=u t) (fun y hy => ⟨du x y ((mem y).1 hy).1,mem_univ _⟩)
      (fun y hy => ⟨du t y ((mem y).1 hy).2,mem_univ _⟩)
      ((init x).trans (init t).symm) ((mem x).2 ⟨own x,hx⟩)
  exact (du t t (own t)).congr_of_eventuallyEq eq

theorem labels (h : Front a) : Nonempty (LabelFlow a) := by
  obtain ⟨L,K,bd,lip⟩ := h.label_bounds
  choose σ init d using global_solution bd lip
  refine ⟨⟨σ,init,d,?_⟩⟩
  intro s u hu du
  exact ODE_solution_unique_univ (v:=fun _ x => -a.G x) (s:=fun _ => univ)
    (fun _ => lip.lipschitzOnWith) (fun t => ⟨du t,mem_univ _⟩)
    (fun t => ⟨d s t,mem_univ _⟩) (hu.trans (init s).symm)

end Matching.Front
end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.Matching.Front.labels
#print axioms LengthGrowth.RotatingFront.LabelFlow.strictMono
#print axioms LengthGrowth.RotatingFront.LabelFlow.surjective
