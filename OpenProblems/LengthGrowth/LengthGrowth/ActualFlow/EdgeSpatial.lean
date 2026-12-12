import LengthGrowth.ActualFlow.EdgeH2

/-! A continuous low-order time trace retains the spatial Sobolev
relations and the appropriate endpoint condition at every time. -/

noncomputable section
open MeasureTheory Set Filter Topology

namespace LengthGrowth.RotatingFront.Rows.Edge

variable {V : Submodule ℂ Jet} {p : Time V} {U : ℝ → Fin 3 → H}

/-- The half-line derivative relation is closed in the product of L² spaces. -/
theorem spatial_closed : IsClosed {y : H × H | rep y.1 y.2 =ᵐ[half] ⇑y.1} := by
  apply IsSeqClosed.isClosed
  intro d a hd ha
  change ∀ n, rep (d n).1 (d n).2 =ᵐ[half] ⇑(d n).1 at hd
  change rep a.1 a.2 =ᵐ[half] ⇑a.1
  have hf : Tendsto (fun n => (d n).1) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp ha
  obtain ⟨φ,hφ,hφae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [hφae,half_pos,ae_all_iff.mpr hd] with s hl hs he
  have hr := ((rep_cont s hs.le).tendsto a).comp ha
  exact tendsto_nhds_unique ((hr.comp hφ.tendsto_atTop).congr'
    (Eventually.of_forall fun n => he (φ n))) hl

/-- Pass a closed condition on two components to the continuous trace. -/
theorem LowTrace.pair (hu : LowTrace p U) (i j : Fin 3) {s : Set (H × H)}
    (hs : IsClosed s) (hv : ∀ d : V, (d.val (Fin.castLE (by decide : 3 ≤ 5) i),
      d.val (Fin.castLE (by decide : 3 ≤ 5) j)) ∈ s) (t : ℝ) :
    (U t i, U t j) ∈ s := by
  have hc : Continuous (fun u => (U u i, U u j)) :=
    (continuous_apply i |>.comp hu.1).prodMk (continuous_apply j |>.comp hu.1)
  have ha : ∀ᵐ u ∂volume, (U u i, U u j) ∈ s := by
    filter_upwards [hu.2] with u h
    rw [h i,h j]
    exact hv (p u)
  exact (hs.preimage hc).closure_subset (Measure.dense_of_ae ha t)

/-- The first two spatial derivatives still agree with the continuous time trace. -/
theorem LowTrace.spatial (hu : LowTrace p U) (hv : ∀ d : V, Compatible d.val)
    (t : ℝ) (i : Fin 2) :
    rep (U t i.castSucc) (U t i.succ) =ᵐ[half] ⇑(U t i.castSucc) := by
  refine hu.pair i.castSucc i.succ spatial_closed (fun d => ?_) t
  exact hv d (Fin.castLE (by decide : 2 ≤ 4) i)

/-- The odd extension imposes a zero value at the origin. -/
theorem LowTrace.odd_zero {p : Time D} (hu : LowTrace p U) (t : ℝ) :
    rep (U t 0) (U t 1) 0 = 0 :=
  hu.pair 0 1 (isClosed_eq (rep_cont 0 le_rfl) (continuous_const (y := 0)))
    (fun d => d.property.2.1) t

/-- The even extension imposes a zero first derivative at the origin. -/
theorem LowTrace.even_zero {p : Time E} (hu : LowTrace p U) (t : ℝ) :
    rep (U t 1) (U t 2) 0 = 0 :=
  hu.pair 1 2 (isClosed_eq (rep_cont 0 le_rfl) (continuous_const (y := 0)))
    (fun d => d.property.2.1) t

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.LowTrace.spatial
#print axioms LengthGrowth.RotatingFront.Rows.Edge.LowTrace.odd_zero
#print axioms LengthGrowth.RotatingFront.Rows.Edge.LowTrace.even_zero
