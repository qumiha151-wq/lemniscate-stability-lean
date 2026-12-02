import SolitonClassification.SingleTaylorDiskCircle
import SolitonClassification.ComplexStressLocalExistence

noncomputable section
open Set Metric Complex Filter
open scoped Topology ENNReal
namespace ClosedSimilarity.ComplexStress

/-- Translation does not change the autonomous complex stress equation. -/
theorem Solves.translate_disk {a b x c : ℂ} {r : ℝ} {Y : ℂ → State}
    (h : Solves a b Y (ball (c+x) r)) :
    Solves a b (fun z => Y (z+x)) (ball c r) := by
  have hit (z : ℂ) (hz : z ∈ ball c r) : z+x ∈ ball (c+x) r := by simpa using hz
  refine ⟨fun z hz => (h.analytic _ (hit z hz)).comp (f:=fun w : ℂ => w+x) (by fun_prop),fun z hz => ?_⟩
  simpa [Function.comp_def] using (h.derivative _ (hit z hz)).scomp z ((hasDerivAt_id z).add_const x)

/-- A state bounded on an open solution disk extends to a strictly larger
concentric disk, including the full old boundary at once. -/
theorem bounded_disk_enlargement {a b c : ℂ} {r : ℝ} {Y : ℂ → State} (hr : 0<r)
    (sy : Solves a b Y (ball c r)) (cap : ∃M : ℝ,0≤M ∧ ∀z∈ball c r, ‖Y z‖≤M) :
    ∃(d : ℝ) (Z : ℂ → State),0<d ∧ Solves a b Z (ball c (r+d)) ∧ EqOn Z Y (ball c r) := by
  obtain ⟨M,hm,bound⟩:=cap
  obtain ⟨d,hd,localChart⟩:=stress_uniform_existence a b M hm
  let W := fun z => Y (z+c)
  have iw : Solves a b W (ball 0 r) :=
    Solves.translate_disk (x:=c) (c:=0) (by simpa using sy)
  obtain ⟨Z,sz,agree⟩:=disk_enlargement hr hd iw (fun x hx => by
    have inner : x+c∈ball c r := by simpa [mem_ball,dist_eq_norm] using hx
    obtain ⟨g,base,sg⟩:=localChart x (W x) (bound _ inner)
    exact ⟨g,sg,base⟩)
  refine ⟨d,fun z => Z (z+(-c)),hd,Solves.translate_disk (by simpa using sz),fun z hz => ?_⟩
  have inner : z+(-c)∈ball (0:ℂ) r := by simpa [mem_ball,dist_eq_norm,sub_eq_add_neg] using hz
  simpa [W] using agree inner

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.bounded_disk_enlargement
