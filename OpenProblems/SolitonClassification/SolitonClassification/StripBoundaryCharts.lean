import SolitonClassification.StripMaximalTrace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip

/-- A normalized meromorphic continuation across a specified boundary point
that agrees with the given branch on the interior side. -/
def BoundaryGerm (f:ℂ→ℂ) (H:ℝ) (z:ℂ) : Prop :=
  ∃ (U:Set ℂ) (g:ℂ→ℂ), IsOpen U ∧ z∈U ∧ MeromorphicNFOn g U ∧ EqOn g f (U∩strip H)

def box (c H d:ℝ) : Set ℂ := {z | |z.re-c|<d ∧ |z.im-H|<d}

theorem box_open (c H d:ℝ) : IsOpen (box c H d) :=
  (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const).inter
  (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)

theorem box_convex (c H d:ℝ) : Convex ℝ (box c H d) := by
  have eq : box c H d = (reCLM ⁻¹' Ioo (c-d) (c+d)) ∩ (imCLM ⁻¹' Ioo (H-d) (H+d)) := by
    ext z
    change (|z.re-c|<d ∧ |z.im-H|<d) ↔
      (c-d<z.re ∧ z.re<c+d) ∧ (H-d<z.im ∧ z.im<H+d)
    rw [abs_lt,abs_lt]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;> linarith
  rw [eq]
  exact ((convex_Ioo _ _).linear_preimage reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage imCLM.toLinearMap)

def BoxExtends (f:ℂ→ℂ) (H c d:ℝ) (g:ℂ→ℂ) : Prop :=
  MeromorphicNFOn g (box c H d) ∧ EqOn g f (box c H d∩strip H)

private theorem normalized_translate {g:ℂ→ℂ} {z:ℂ} (c:ℝ) (ng:MeromorphicNFAt g (z+c)) :
    MeromorphicNFAt (fun u:ℂ=>g (u+c)) z := by
  apply (meromorphicNFAt_comp_iff_of_deriv_ne_zero (analyticAt_id.add analyticAt_const) _).mpr ng
  have ht:HasDerivAt (fun u:ℂ=>u+c) 1 z:= (hasDerivAt_id z).add_const (c:ℂ)
  change deriv (fun u:ℂ=>u+c) z ≠ 0
  rw [ht.deriv]
  norm_num

theorem Represents.horizontal {H L:ℝ} (hp:0<H) {k:ℝ→ℝ} {f:ℂ→ℂ}
    (r:Represents k H f) (period:Function.Periodic k L) (n:ℤ) :
    ∀z∈strip H,f (z+(n • L:ℝ))=f z := by
  let t:=n • L
  have rep : Represents k H (fun z:ℂ=>f (z+t)) := by
    refine ⟨fun z hz=>normalized_translate t (r.normal (by simpa [strip] using hz)),?_,?_⟩
    · intro s
      have a:AnalyticAt ℂ f ((s:ℂ)+t):=by simpa using r.axis (s+t)
      exact a.comp (f:=fun z:ℂ=>z+t) (analyticAt_id.add analyticAt_const)
    · intro s
      have rt : f ((s:ℂ)+t)=((k (s+t)):ℂ) := by simpa only [Complex.ofReal_add] using r.trace (s+t)
      exact rt.trans (congrArg Complex.ofReal (period.zsmul n s))
  exact fun z hz=>rep.unique hp r hz

theorem uniform_boundary_boxes {H L:ℝ} (hp:0<H) (lp:0<L) {k:ℝ→ℝ} {f:ℂ→ℂ}
    (rep:Represents k H f) (period:Function.Periodic k L)
    (all:∀t∈Icc 0 L,BoundaryGerm f H ⟨t,H⟩) :
    ∃d:ℝ,0<d ∧ d<H ∧ ∀c:ℝ,∃g:ℂ→ℂ,BoxExtends f H c d g := by
  choose U g op hit mer eq using (fun t:Icc 0 L=>all t t.2)
  let line : ℝ→ℂ:=fun t=>⟨t,H⟩
  have cont : Continuous line := by
    have eq : line=(fun t:ℝ=>(t:ℂ)+(H:ℂ)*I) := by
      funext t; apply Complex.ext <;> simp [line]
    rw [eq]
    exact continuous_ofReal.add continuous_const
  have cover : line '' Icc 0 L ⊆ ⋃ t,U t := by
    rintro _ ⟨t,ht,rfl⟩
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,hit _⟩
  obtain ⟨δ,dp,balls⟩:=lebesgue_number_lemma_of_metric (isCompact_Icc.image cont) op cover
  let d:=min (δ/3) (H/2)
  have pd : 0<d:=lt_min (by positivity) (by positivity)
  have small : 2*d<δ := by have := min_le_left (δ/3) (H/2);dsimp [d];linarith
  refine ⟨d,pd,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro c
  obtain ⟨n,hn,_⟩:=existsUnique_add_zsmul_mem_Ico lp c 0
  let shift:=n • L
  have hc : c+shift∈Icc 0 L := ⟨hn.1,by simpa [shift] using hn.2.le⟩
  obtain ⟨i,ball_sub⟩:=balls (line (c+shift)) ⟨c+shift,hc,rfl⟩
  have into (z:ℂ) (hz:z∈box c H d) : z+shift∈U i := by
    apply ball_sub
    rw [mem_ball,dist_eq_norm]
    have est:=norm_le_abs_re_add_abs_im (z+(shift:ℂ)-line (c+shift))
    have re : (z+(shift:ℂ)-line (c+shift)).re=z.re-c := by simp [line]
    have im : (z+(shift:ℂ)-line (c+shift)).im=z.im-H := by simp [line]
    rw [re,im] at est
    linarith [hz.1,hz.2]
  refine ⟨fun z=>g i (z+shift),fun z hz=>normalized_translate _ (mer i (into z hz)),?_⟩
  intro z hz
  have inS : z+shift∈strip H := by simpa [strip] using hz.2
  exact (eq i ⟨into z hz.1,inS⟩).trans (rep.horizontal hp period n z hz.2)

end ClosedSimilarity.CurvatureStrip
