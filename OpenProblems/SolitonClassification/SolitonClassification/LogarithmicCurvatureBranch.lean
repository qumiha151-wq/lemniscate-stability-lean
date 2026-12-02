import SolitonClassification.ContinuationWinding
import SolitonClassification.ContinuationAtlas

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function Metric
open scoped Topology Classical
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature RamifiedBounded

/-- A scalar curvature on the log half-plane with the actual local physical
equation in ordinary complex arclength. Values at poles use meromorphic normal form. -/
structure LogCurvatureBranch (A:GermFamily) (a b:ℝ) (x:ℂ) (R:ℝ) where
  value : ℂ→ℂ
  chart : ∀z∈logDisk R,∃g:ℂ→ℂ,A.admits (x+Complex.exp z) g ∧
    (value=ᶠ[𝓝 z] fun w=>g (x+Complex.exp w)) ∧
    (ordinaryResidual a b g=ᶠ[𝓝[≠] (x+Complex.exp z)] fun _=>0)

theorem LogCurvatureBranch.normal {A a b x R} (L:LogCurvatureBranch A a b x R) {z:ℂ} (hz:z∈logDisk R) :
    MeromorphicNFAt L.value z := by
  obtain ⟨g,ad,eq,_⟩:=L.chart z hz
  exact (meromorphicNFAt_congr eq).mpr ((A.normal ad).comp_analyticAt (g:=fun w:ℂ=>x+Complex.exp w) (by fun_prop))

theorem shift_mem_logDisk (R:ℝ) (z:ℂ) (n:ℕ) : z+(n:ℂ)*turn∈logDisk R ↔ z∈logDisk R := by
  change ‖Complex.exp _‖<R ↔ ‖Complex.exp z‖<R
  simp only [Complex.exp_add,exp_nat_turn,mul_one]

theorem subtract_mem_logDisk (R:ℝ) (z:ℂ) (n:ℕ) : z-(n:ℂ)*turn∈logDisk R ↔ z∈logDisk R := by
  simpa only [sub_add_cancel] using (shift_mem_logDisk R (z-(n:ℂ)*turn) n).symm

theorem LogCurvatureBranch.repeat_on_disk {A a b x R} (L:LogCurvatureBranch A a b x R)
    (rp:0<R) {i j:ℕ} (lt:i<j) {z:ℂ} (hz:z∈logDisk R)
    (coincide:(fun v:ℂ=>L.value (v+(i:ℂ)*turn))=ᶠ[𝓝 z] fun v=>L.value (v+(j:ℂ)*turn)) :
    ∀u∈logDisk R,L.value (u+((j-i:ℕ):ℂ)*turn)=L.value u := by
  have normal (n:ℕ) (w:ℂ) (hw:w∈logDisk R) : MeromorphicNFAt (fun v:ℂ=>L.value (v+(n:ℂ)*turn)) w :=
    (L.normal ((shift_mem_logDisk R w n).mpr hw)).comp_analyticAt (g:=fun v:ℂ=>v+(n:ℂ)*turn) (by fun_prop)
  have eq:=normalized_identity_on (U:=logDisk R) (logDisk_convex rp).isPreconnected (normal i) (normal j) hz coincide
  intro u hu
  have e:=eq ((subtract_mem_logDisk R u i).mpr hu)
  change L.value (u-(i:ℂ)*turn+(i:ℂ)*turn)=L.value (u-(i:ℂ)*turn+(j:ℂ)*turn) at e
  rw [sub_add_cancel] at e
  rw [Nat.cast_sub lt.le]
  convert e.symm using 2
  ring

def LogCurvatureBranch.padded {A a b x R} (L:LogCurvatureBranch A a b x R) (z:ℂ) :=
  if z∈logDisk R then L.value z else 0

theorem LogCurvatureBranch.padded_eq {A a b x R} (L:LogCurvatureBranch A a b x R) {z:ℂ} (hz:z∈logDisk R) :
    L.padded=ᶠ[𝓝 z] L.value :=
  Filter.mem_of_superset ((logDisk_open R).mem_nhds hz) (fun _ h=>if_pos h)

theorem LogCurvatureBranch.padded_period {A a b x R} (L:LogCurvatureBranch A a b x R) {q:ℕ}
    (coincide:∀u∈logDisk R,L.value (u+(q:ℂ)*turn)=L.value u) : Periodic L.padded ((q:ℂ)*turn) := by
  intro u
  by_cases hu:u∈logDisk R
  · simp only [padded,if_pos hu,if_pos ((shift_mem_logDisk R u q).mpr hu),coincide u hu]
  · simp only [padded,if_neg hu,if_neg (fun h=>hu ((shift_mem_logDisk R u q).mp h))]

end ClosedSimilarity.CurvatureContinuation

