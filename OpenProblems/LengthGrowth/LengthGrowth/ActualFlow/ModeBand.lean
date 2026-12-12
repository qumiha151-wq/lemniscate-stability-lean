import LengthGrowth.ActualFlow.ModeOde
import LengthGrowth.ActualFlow.PassBand

/-! Apply the finite-band energy estimate to the global weak solution.
A single lower bound for the principal coefficient works at all orders
and for all subintervals of a fixed time window. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

theorem UnitFlow.mode_coercive (h : UnitFlow R ω l W Q) (hT : 0 < T) :
    ∃ α : ℝ, 0 < α ∧ ∀ t ∈ Icc 0 T, α ≤ (l t)⁻¹ ^ 4 := by
  have hc : Continuous (fun t => (l t)⁻¹ ^ 4) :=
    (h.length.inv₀ (fun t => (zero_lt_one.trans_le (h.lower t)).ne')).pow 4
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  exact ⟨(l x)⁻¹ ^ 4,pow_pos (inv_pos.mpr (zero_lt_one.trans_le (h.lower x))) _,fun _ ht => hx ht⟩

theorem UnitFlow.mode_band (h : UnitFlow R ω l W Q)
    {α s : ℝ} (hα : 0 < α) (ha : ∀ t ∈ Icc 0 T, α ≤ (l t)⁻¹ ^ 4)
    (hs : 0 < s) (ht : s ≤ T)
    {ι : Type*} (I : Finset ι) (ξ : ι → ℝ) (hx : ∀ i ∈ I, 1 ≤ ξ i)
    (hc : ∀ i ∈ I, Real.cos (ξ i) = 0) (n : ℕ) :
    ∀ t ∈ Icc s T,
      bandEnergy I ξ (fun i => modeValue W (ξ i)) (n+2) t +
        α/4 * (∫ r in s..t, bandEnergy I ξ (fun i => modeValue W (ξ i)) (n+4) r) ≤
      bandEnergy I ξ (fun i => modeValue W (ξ i)) (n+2) s +
        4/α * (∫ r in s..T, bandEnergy I ξ (fun i => modeForce l W (ξ i)) n r) := by
  have hq : ∀ᵐ t ∂volume.restrict (Ioc s T), α ≤ (l t)⁻¹ ^ 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
      ha t ⟨(hs.trans ht.1).le,ht.2⟩
  refine pass_band I ξ (fun i => modeValue W (ξ i)) (fun i => modeForce l W (ξ i))
    ht hα (fun i hi => by nlinarith [hx i hi]) hq
    (fun i hi => (h.mode_ode (hc i hi) hs ht).1) ?_
    (fun i hi => (h.mode_ode (hc i hi) hs ht).2) n
  intro i hi
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    ((h.mode_lower_square_all (hs.trans_le ht) (ξ i)).mono_set (Ioc_subset_Ioc_left hs.le))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_band
