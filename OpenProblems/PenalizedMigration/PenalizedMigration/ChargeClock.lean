import Migration.AngularPhysicalEvolution

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open OneSided

structure ClockPath (h T : ℝ) (R c : ℝ → ℝ) : Prop where
  pos : 0 < T
  cont : Continuous c
  start : c 0 = 0
  finish : c T = h
  into : MapsTo c (Icc 0 T) (Icc 0 h)
  inside : MapsTo c (Ioo 0 T) (Ioo 0 h)
  smooth : ContDiffOn ℝ ∞ c (Ioo 0 T)
  speed : ∀ t ∈ Ioo 0 T, HasDerivAt c ((R (c t))⁻¹ ^ 4) t

private theorem smooth_clock {T h : ℝ} {R c : ℝ → ℝ} (cc : Continuous c)
    (pos : ∀ u, 0<R u) (sm : ContDiffOn ℝ ∞ R (Ioo 0 h))
    (inside : MapsTo c (Ioo 0 T) (Ioo 0 h))
    (speed : ∀ t ∈ Ioo 0 T, HasDerivAt c ((R (c t))⁻¹ ^ 4) t) :
    ContDiffOn ℝ ∞ c (Ioo 0 T) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact cc.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (speed t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have p : ContDiffOn ℝ k (fun t => R (c t)) (Ioo 0 T) :=
      (contDiffOn_infty.mp sm k).comp ih inside
    exact ((p.inv (fun t _ => (pos (c t)).ne')).pow 4).congr (fun t ht => (speed t ht).deriv)

theorem clock_path {h : ℝ} (hh : 0<h) {R : ℝ → ℝ}
    (cr : ContinuousOn R (Icc 0 h)) (pos : ∀ u, 0<R u) (sm : ContDiffOn ℝ ∞ R (Ioo 0 h)) :
    ∃ T c, ClockPath h T R c := by
  let P := projIcc 0 h hh.le
  let q := fun u => (R (P u).val)⁻¹
  have cq : Continuous q := ((continuousOn_iff_continuous_domRestrict.mp cr).comp
    continuous_projIcc).inv₀ (fun u => (pos _).ne')
  have qp : ∀ u, 0<q u := fun u => inv_pos.mpr (pos _)
  obtain ⟨hp,c,cc,cs,ce,inv,sp⟩ := Clock.exists_inverse q cq qp hh
  let T := Clock.elapsed q 0 h
  have inside : MapsTo c (Ioo 0 T) (Ioo 0 h) := by
    intro t ht
    obtain ⟨inc,val⟩ := inv _ (Ioo_subset_Icc_self ht)
    refine ⟨lt_of_le_of_ne inc.1 ?_,lt_of_le_of_ne inc.2 ?_⟩
    · intro e
      rw [←e,Clock.elapsed,intervalIntegral.integral_same] at val
      exact ht.1.ne val
    · intro e
      rw [e] at val
      exact ht.2.ne val.symm
  have d (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt c ((R (c t))⁻¹ ^ 4) t := by
    simpa only [q,P,projIcc_of_mem hh.le (Ioo_subset_Icc_self (inside ht))] using sp t ht
  exact ⟨T,c,hp,cc,cs,ce,fun _ ht => (inv _ ht).1,inside,smooth_clock cc pos sm inside d,d⟩

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.clock_path
