import SolitonClassification.Limits.ScaleTrajectory

/-! # Uniform convergence of the periodic path at arbitrary moving phases -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem sample_wave {z : ℕ → Wave} {v : Wave} {a : ℝ} (b : Tendsto z atTop (𝓝 v))
    (k : ∀ t, atPhase v t=a) (x : ℕ → ℝ) :
    Tendsto (fun n => atPhase (z n) (x n)) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro δ d
  filter_upwards [Metric.tendsto_nhds.mp b δ d] with n i
  rw [dist_eq_norm] at i
  rw [dist_eq_norm,←k (x n)]
  exact (at_bound (z n-v) (x n)).trans_lt i

theorem compare_sample {s : ℕ → ℝ} {z : ℕ → Box} {q : ℝ}
    (m : Tendsto s atTop (𝓝 1)) (d : Tendsto z atTop (𝓝 (base q))) (x : ℕ → ℝ) :
    Tendsto (fun n => rescale (s n) (z n) (x n)) atTop (𝓝 (circle q)) := by
  have a := m.mul (sample_wave d.fst_nhds (a:=0) (fun _ => rfl) x)
  have b := m.mul (sample_wave d.snd_nhds.fst_nhds (a:=q) (fun _ => mul_one _) x)
  have c := (m.div (sample_wave d.snd_nhds.snd_nhds.fst_nhds (a:=1)
    (fun _ => rfl) x) one_ne_zero).pow 2
  rw [one_mul] at a b
  rw [div_one,one_pow] at c
  exact a.prodMk_nhds (b.prodMk_nhds (c.prodMk_nhds tendsto_const_nhds))

theorem compare_near {s : ℕ → ℝ} {z : ℕ → Box} {q : ℝ}
    (m : Tendsto s atTop (𝓝 1)) (d : Tendsto z atTop (𝓝 (base q))) (r : ℕ → ℝ) :
    Near (fun n => comparePath (r n) (s n) (z n)) (circle q) := by
  intro δ j
  by_contra h
  obtain ⟨φ,i,k⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  choose y b using fun n => not_forall.mp (k n)
  have a := compare_sample (m.comp i.tendsto_atTop) (d.comp i.tendsto_atTop)
    (fun n => r (φ n)*y n)
  obtain ⟨n,l⟩ := (Metric.tendsto_nhds.mp a δ j).exists
  exact b n l

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.compare_sample
#print axioms ClosedSimilarity.Limits.Branch.compare_near
