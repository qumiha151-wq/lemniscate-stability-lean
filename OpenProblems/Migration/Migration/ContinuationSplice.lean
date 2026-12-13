import Migration.ContinuationPath

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}

private theorem at_spot {F : ℝ → ℝ → ℝ}
    (hc : Continuous (fun z : ℝ×ℝ => F z.1 z.2)) (x : ℝ) :
    Continuous (fun t => F t x) := hc.comp (continuous_id'.prodMk continuous_const)

private theorem at_shift {F : ℝ → ℝ → ℝ}
    (hc : Continuous (fun z : ℝ×ℝ => F z.1 z.2)) (x c : ℝ) :
    Continuous (fun t => F (t-c) x) := (at_spot hc x).comp (continuous_id'.sub continuous_const)

private theorem rate_integral (p : PhasePath h θ) (x t : ℝ) (ht : t ∈ Icc 0 h) :
    (∫ r in (0:ℝ)..t, phaseRate (θ r) x) = θ t x - θ 0 x := by
  have c : Continuous (fun r => θ r x) := p.cont.comp (continuous_id'.prodMk continuous_const)
  have d : Continuous (fun r => phaseRate (θ r) x) :=
    at_spot (F:=fun t => phaseRate (θ t)) p.rhs_cont x
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 c.continuousOn
    (fun r hr => p.rate r ⟨hr.1, hr.2.trans_le ht.2⟩ x) (d.intervalIntegrable ..)

/-- The matching phase has all spatial jets in common at the join.
The primitive identity on both sides supplies the two-sided time derivative. -/
theorem PhasePath.splice (p : PhasePath h θ) (q : PhasePath k ψ) (hh : 0 < h) (_hk : 0 < k)
    (seam : θ h = ψ 0) :
    ∃ χ : ℝ → ℝ → ℝ, PhasePath (h+k) χ ∧
      (∀ t ∈ Icc 0 h, χ t = θ t) ∧ (∀ t ∈ Icc 0 k, χ (h+t) = ψ t) := by
  let χ := fun t => if t ≤ h then θ t else ψ (t-h)
  have left (t : ℝ) (ht : t ≤ h) : χ t = θ t := if_pos ht
  have right (t : ℝ) (ht : h ≤ t) : χ t = ψ (t-h) := by
    rcases ht.eq_or_lt with he|he
    · subst t
      rw [left _ le_rfl, sub_self, seam]
    · exact if_neg (not_le.mpr he)
  refine ⟨χ, ⟨?_, ?_, ?_, ?_⟩, fun t ht => left t ht.2, ?_⟩
  · intro t
    rcases le_total t h with ht|ht
    · rw [left _ ht]; exact p.smooth t
    · rw [right _ ht]; exact q.smooth _
  · intro t
    rcases le_total t h with ht|ht
    · rw [left _ ht]; exact p.periodic t
    · rw [right _ ht]; exact q.periodic _
  · intro j
    have c : Continuous (fun z : ℝ×ℝ => iteratedDeriv j (ψ (z.1-h)) z.2) :=
      (q.joint j).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    apply ((p.joint j).if_le c continuous_fst (continuous_const (y:=h)) ?_).congr
    · intro z
      by_cases u : z.1 ≤ h
      · rw [if_pos u, left _ u]
      · rw [if_neg u, right _ (not_le.mp u).le]
    · intro z hz
      rw [hz, sub_self, seam]
  · intro t ht x
    let d := fun r => phaseRate (χ r) x
    have cp : Continuous (fun r => phaseRate (θ r) x) :=
      at_spot (F:=fun t => phaseRate (θ t)) p.rhs_cont x
    have cq : Continuous (fun r => phaseRate (ψ (r-h)) x) :=
      at_shift (F:=fun t => phaseRate (ψ t)) q.rhs_cont x h
    have cd : Continuous d := by
      apply (cp.if_le cq continuous_id' (continuous_const (y:=h)) ?_).congr
      · intro r
        unfold d
        by_cases u : r ≤ h
        · rw [if_pos u, left _ u]
        · rw [if_neg u, right _ (not_le.mp u).le]
      · intro r hr
        rw [hr, sub_self, seam]
    have integral_left (r : ℝ) (hr : r ∈ Icc 0 h) :
        (∫ u in (0:ℝ)..r, d u) = θ r x - θ 0 x := by
      rw [← rate_integral p x r hr]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hr.1] at hu
      unfold d
      rw [left u (hu.2.trans hr.2)]
    have eq : (fun r => χ r x) =ᶠ[𝓝 t] fun r => (∫ u in (0:ℝ)..r, d u) + θ 0 x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rcases le_total r h with u|u
      · rw [integral_left _ ⟨hr.1.le, u⟩, sub_add_cancel, left _ u]
      · have er : (∫ s in h..r, d s) = ψ (r-h) x - ψ 0 x := by
          have hrk : r-h ∈ Icc 0 k := ⟨sub_nonneg.mpr u, by linarith only [hr.2]⟩
          calc
            _ = ∫ s in h..r, phaseRate (ψ (s-h)) x := by
              refine intervalIntegral.integral_congr (fun s hs => ?_)
              rw [uIcc_of_le u] at hs
              unfold d
              rw [right _ hs.1]
            _ = _ := by
              rw [intervalIntegral.integral_comp_sub_right (fun s => phaseRate (ψ s) x),
                sub_self, rate_integral q x _ hrk]
        rw [← intervalIntegral.integral_add_adjacent_intervals (cd.intervalIntegrable 0 h)
          (cd.intervalIntegrable h r), integral_left _ ⟨hh.le,le_rfl⟩, er, seam, right _ u]
        ring
    exact ((cd.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const (θ 0 x)).congr_of_eventuallyEq eq
  · intro t ht
    rw [right _ (le_add_of_nonneg_right ht.1), add_sub_cancel_left]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.splice
