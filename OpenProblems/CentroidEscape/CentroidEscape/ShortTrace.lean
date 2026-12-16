import CentroidEscape.ShortStep

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open MetricStability

def stop (n : ℕ) := n*step
theorem stop_succ (n : ℕ) : stop (n+1) = stop n + step := by
  simp only [stop,Nat.cast_add,Nat.cast_one]
  ring

theorem stop_nonneg (n : ℕ) : 0 ≤ stop n :=
  mul_nonneg (Nat.cast_nonneg _) step_bounds.1.le

theorem stop_zero : stop 0 = 0 := by simp [stop]

theorem Chain.fit {n : ℕ} {u v : Node} {f : ℝ → WeightedState}
    (a : Chain n u v) (small : n ≤ 24) (s : f 0 = nodeValue u)
    (d : ∀ t ∈ Icc 0 (stop n), HasDerivAt f (clippedField (f t)) t) :
    (0 < n → ∀ t ∈ Icc 0 (stop n), f t ∈ innerWeightedTube) ∧
    metricNorm (f (stop n)-nodeValue v) ≤ budget n := by
  induction a with
  | start u =>
    refine ⟨fun h => by omega,?_⟩
    rw [stop_zero,s,sub_self,budget_zero]
    simp [metricNorm,metricEnergy]
  | @append n u v w before p good ih =>
    rw [stop_succ] at d ⊢
    have z := step_bounds.1
    have h := stop_nonneg n
    obtain ⟨first,lower⟩ := ih (by omega) s (fun t ht => d t ⟨ht.1,ht.2.trans (by linarith)⟩)
    let g := fun t => f (stop n+t)
    have dg (t : ℝ) (ht : t ∈ Icc 0 step) : HasDerivAt g (clippedField (g t)) t := by
      have r := d (stop n+t) ⟨add_nonneg h ht.1,add_le_add le_rfl ht.2⟩
      simpa only [Function.comp_def,one_smul,g] using
        (r.scomp t ((hasDerivAt_id' t).const_add (stop n)))
    have b : metricNorm (g 0-nodeValue v) ≤ budget n := by simpa only [g,add_zero] using lower
    obtain ⟨right,e⟩ := Segment.propagate good small dg b
    refine ⟨fun _ t ht => ?_,e⟩
    rcases lt_or_ge t (stop n) with ht' | ht'
    · have m : 0 < n := by
        by_contra! h0
        rw [show n=0 by omega,stop_zero] at ht'
        exact ht'.not_ge ht.1
      exact first m t ⟨ht.1,ht'.le⟩
    · have r := right (t-stop n) ⟨sub_nonneg.mpr ht',by linarith only [ht.2]⟩
      simpa only [g,add_sub_cancel] using r

theorem Chain.complete {u v : Node} {f : ℝ → WeightedState}
    (a : Chain 24 u v) (s : f 0 = nodeValue u)
    (d : ∀ t ∈ Icc 0 (stop 24), HasDerivAt f (clippedField (f t)) t) :
    (∀ t ∈ Icc 0 (stop 24), f t ∈ innerWeightedTube) ∧
    ‖f (stop 24)-nodeValue v‖ ≤ (1:ℝ)/10^25 := by
  obtain ⟨k,h⟩ := a.fit le_rfl s d
  exact ⟨k (by decide),((weightedNorm_le_metricNorm _).trans h).trans (budget_small le_rfl)⟩

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Chain.fit
#print axioms CentroidEscape.Short.Chain.complete
