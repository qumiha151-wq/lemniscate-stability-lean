import SolitonClassification.ComplexStressUniqueness
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor

noncomputable section
open Complex Metric Set Filter
open scoped Topology Pointwise
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

structure Solves (a b : ℂ) (Y : ℂ→State) (U : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ Y U
  derivative : ∀z∈U,HasDerivAt Y (field a b (Y z)) z

theorem Solves.mono {a b : ℂ} {Y : ℂ→State} {U V : Set ℂ} (h : Solves a b Y U)
    (sub : V⊆U) : Solves a b Y V :=
  ⟨h.analytic.mono sub,fun z hz=>h.derivative z (sub hz)⟩

theorem Solves.overlap {a b : ℂ} {Y Z : ℂ→State} {U V : Set ℂ}
    (hf : Solves a b Y U) (hg : Solves a b Z V) (uo : IsOpen U) (vo : IsOpen V)
    (uc : Convex ℝ U) (vc : Convex ℝ V) {x : ℂ} (xu : x∈U) (xv : x∈V)
    (same : Y x=Z x) : EqOn Y Z (U∩V) :=
  eqOn_of_state (uo.inter vo) (uc.inter vc).isPreconnected (hf.analytic.mono inter_subset_left)
    (hg.analytic.mono inter_subset_right) (fun z h=>hf.derivative z h.1)
    (fun z h=>hg.derivative z h.2) ⟨xu,xv⟩ same

/-- Agreeing holomorphic solution charts define a solution on their union. -/
theorem glue_solutions {ι : Type*} {a b : ℂ} (U : ι→Set ℂ) (Y : ι→ℂ→State)
    (op : ∀i,IsOpen (U i)) (sol : ∀i,Solves a b (Y i) (U i))
    (compat : ∀i j,EqOn (Y i) (Y j) (U i∩U j)) :
    ∃g,Solves a b g (⋃i,U i) ∧ ∀i,EqOn g (Y i) (U i) := by
  classical
  let g:=fun z=>if h:∃i,z∈U i then Y h.choose z else 0
  have agrees (i : ι) : EqOn g (Y i) (U i) := by
    intro z hz
    have hit : ∃j,z∈U j := ⟨i,hz⟩
    dsimp only [g]
    rw [dif_pos hit]
    exact compat hit.choose i ⟨hit.choose_spec,hz⟩
  have near (i : ι) {z : ℂ} (hz : z∈U i) : g=ᶠ[𝓝 z] Y i :=
    (show ∀ᶠ t in 𝓝 z,t∈U i from (op i).mem_nhds hz).mono (fun _ h=>agrees i h)
  refine ⟨g,⟨?_,?_⟩,agrees⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact (analyticAt_congr (near i hi)).mpr ((sol i).analytic z hi)
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    rw [agrees i hi]
    exact ((sol i).derivative z hi).congr_of_eventuallyEq (near i hi)

/-- Fixed-radius solution disks centered throughout a known disk enlarge it
by that same radius. The midpoint certifies agreement on every pairwise overlap. -/
theorem disk_enlargement {a b : ℂ} {Y : ℂ→State} {r d : ℝ} (rp : 0<r) (dp : 0<d)
    (old : Solves a b Y (ball 0 r))
    (charts : ∀x∈ball (0:ℂ) r,∃Z : ℂ→State,Solves a b Z (ball x d) ∧ Z x=Y x) :
    ∃Z : ℂ→State,Solves a b Z (ball 0 (r+d)) ∧ EqOn Z Y (ball 0 r) := by
  classical
  let I:=ball (0:ℂ) r
  choose H hH init using fun i : I=>charts i i.property
  let U:=fun i:I=>ball (i:ℂ) d
  have inner (i : I) : EqOn (H i) Y (U i ∩ I) :=
    (hH i).overlap old isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
      (mem_ball_self dp) i.property (init i)
  have overlap (i j : I) : EqOn (H i) (H j) (U i ∩ U j) := by
    intro z hz
    let m:=midpoint ℝ (i:ℂ) (j:ℂ)
    have dc : dist (i:ℂ) (j:ℂ)<d+d :=
      (dist_triangle _ z _).trans_lt (add_lt_add (dist_comm z i ▸ hz.1) hz.2)
    have mi : m∈U i := by
      change dist (midpoint ℝ (i:ℂ) (j:ℂ)) i<d
      rw [dist_midpoint_left]
      norm_num at *
      linarith
    have mj : m∈U j := by
      change dist (midpoint ℝ (i:ℂ) (j:ℂ)) j<d
      rw [dist_midpoint_right]
      norm_num at *
      linarith
    have m0 : m∈I := (convex_ball (0:ℂ) r).midpoint_mem i.property j.property
    exact (hH i).overlap (hH j) isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
      mi mj ((inner i ⟨mi,m0⟩).trans (inner j ⟨mj,m0⟩).symm) hz
  obtain ⟨Z,sz,cz⟩:=glue_solutions U H (fun _=>isOpen_ball) hH overlap
  refine ⟨Z,sz.mono ?_,?_⟩
  · intro z hz
    have rep : z∈ball (0:ℂ) r+ball (0:ℂ) d := by
      simpa only [ball_add_ball rp dp,zero_add] using hz
    obtain ⟨i,hi,w,hw,rfl⟩:=rep
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,by simpa [U,dist_eq_norm] using hw⟩
  · intro x hx
    exact (cz ⟨x,hx⟩ (mem_ball_self dp)).trans (init ⟨x,hx⟩)

end ClosedSimilarity.ComplexStress

