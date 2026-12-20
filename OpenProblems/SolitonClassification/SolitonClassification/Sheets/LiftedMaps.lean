import SolitonClassification.Sheets.SpinningModel

/-! # Smooth joint endpoint for the position variables and unwrapped angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
abbrev ReturnMap := Launch → Family.Data Frame
def seed (σ t H : ℝ) : Launch := (Cycles.center H,initialFrame σ t)
def Shot (θ : ℝ) (w : Launch) (j : Index) (u : Frame) :=
  ∃ z, (read4 (turnSampler θ)).Solves force4 tube j w.1 w.2 z ∧ z 1=u

structure Ready (θ : ℝ) (a : Launch) (G : ReturnMap) : Prop where
  smooth : ContDiffAt ℝ ∞ G a
  shots : ∃ N : ℕ, ∀ᶠ v in 𝓝 a, ∀ j : Index, (N:Index)≤j → Shot θ v j (G v j)

theorem prepare {σ t : ℝ} (h : Sign σ) (i : 0<t) (θ H : ℝ) :
    ∃ G, Ready θ (seed σ t H) G := by
  let b := seed σ t H
  let q : Launch → Family.Data Control := fun v => Family.constant v.1
  let x : Launch → Family.Data Frame := fun v => Family.constant v.2
  have a : (read4 (turnSampler θ)).Solves force4 tube ⊤ (q b ⊤) (x b ⊤)
      (spinModel σ t H) := spin_path h i _ _
  have c : ContDiff ℝ ∞ q := by unfold q;fun_prop
  have d : ContDiff ℝ ∞ x := by unfold x;fun_prop
  obtain ⟨N,S,_,r⟩ := a.averaging (a:=b) (q:=q) (x:=x) tube_open force4_cd
    (Eventually.of_forall fun _ => c.contDiffAt) (Eventually.of_forall fun _ => d.contDiffAt)
  refine ⟨fun v => sectionAt 1 (S v), (sectionAt (E:=Frame) 1).contDiff.contDiffAt.comp b
    r.self_of_nhds.1,N,?_⟩
  filter_upwards [r] with v m j l
  exact ⟨_,m.2 j l,by rw [slice,clip_one];rfl⟩

variable {θ : ℝ} {a : Launch} {G : ReturnMap}

theorem Ready.here (v : Ready θ a G) :
    ∀ᶠ b in 𝓝 a, Shot θ b ⊤ (G b ⊤) := by
  obtain ⟨_,r⟩ := v.shots
  exact r.mono fun _ u => u ⊤ le_top

theorem Shot.end_eq {w : Launch} {j : Index} {u : Frame} (b : Shot θ w j u)
    {z : ℝ → Frame} (e : (read4 (turnSampler θ)).Solves force4 tube j w.1 w.2 z) :
    z 1=u := by
  obtain ⟨_,y,d⟩ := b
  exact (e.unique y tube_open force4_cd (right_mem_Icc.mpr zero_le_one)).trans d

theorem Ready.model {σ t H : ℝ} (v : Ready θ (seed σ t H) G) (h : Sign σ) (i : 0<t) :
    G (seed σ t H) ⊤=spinModel σ t H 1 :=
  (v.here.self_of_nhds.end_eq (spin_path h i _ _)).symm
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.prepare
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Ready.model
