import SolitonClassification.Reflection.ShootPosition

/-! # The graph of high-frequency arcs meeting the second reflection section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

theorem beyond {M N : ℕ} {n : Index} (p : (max M N:ℕ)≤n) :
    (M:Index)≤n ∧ (N:Index)≤n :=
  ⟨le_trans (by exact_mod_cast le_max_left M N) p,
   le_trans (by exact_mod_cast le_max_right M N) p⟩

def onGraph (g : Heights) (t : ℝ) := assemble (constant t,g t)

theorem onGraph_cd {g : Heights} {t : ℝ} (h : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (onGraph g) t :=
  (assemble (X:=Index) (E:=ℝ) (P:=ℝ)).contDiff.contDiffAt.comp t
    ((constant (E:=ℝ) (X:=Index)).contDiff.contDiffAt.prodMk h)

structure Hits (t H : ℝ) (n : Index) (z : ℝ → State) : Prop where
  pos : 0<H
  solves : Flight (t,H) n z
  hit : (z 1).1.1=0

structure Section (g : Heights) (Z : Pieces) (N : ℕ) (t : ℝ) : Prop where
  ratio : t∈Ioo (0:ℝ) 1
  height : ContDiffAt ℝ ∞ g t
  graph : g t ⊤=quarterMass t
  smooth : ContDiffAt ℝ ∞ Z t
  arc : ∀ n : Index, (N:Index)≤n → Hits t (g t n) n (slice (Z t) n)

theorem sections {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (N : ℕ) (g : Heights) (Z : Pieces), ∀ᶠ t in 𝓝 a, Section g Z N t := by
  obtain ⟨N,S,p⟩ := flights i.1 (quarterMass a)
  obtain ⟨M,g,u⟩ := shoot_position i p
  have k := u.mono fun _ s => onGraph_cd s.1
  have b : ∀ᶠ v in 𝓝 (onGraph g a ⊤), ContDiffAt ℝ ∞ S v ∧ (Running N S v ∧ 0<v.2) := by
    rw [onGraph,assemble_apply,constant_apply,u.self_of_nhds.2.1]
    filter_upwards [p,(continuous_snd.tendsto (a,quarterMass a)).eventually
      (lt_mem_nhds (quarterMass_pos a))] with v y d
    exact ⟨y.2.1,y,d⟩
  obtain ⟨L,Z,w⟩ := substitute_path (p:=fun v => Running N S v ∧ 0<v.2) k b
  refine ⟨max N (max M L),g,Z,?_⟩
  filter_upwards [u,w,isOpen_Ioo.mem_nhds i] with t h f j
  refine ⟨j,h.1,h.2.1,f.1,fun n l => ?_⟩
  obtain ⟨l₁,l₂⟩ := beyond l
  obtain ⟨l₃,l₄⟩ := beyond l₂
  obtain ⟨v,s,d⟩ := f.2 n l₄
  have eq : slice (Z t) n=slice (S (t,g t n)) n := funext fun x => v (clip x)
  rw [eq]
  refine ⟨d,s.2.2 n l₁,?_⟩
  have r := h.2.2 n l₃
  rw [sectionX,last_eq] at r
  exact r

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.sections
