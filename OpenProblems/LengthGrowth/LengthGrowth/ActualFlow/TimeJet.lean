import LengthGrowth.ActualFlow.ArcVelBase
import LengthGrowth.ActualFlow.StripOutcome
import LengthGrowth.ActualFlow.ArcSwap

/-! The first time derivative of every spatial derivative. Integrate
the classical equation in time, then differentiate on the closed
spatial interval. This retains both one-sided traces. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join.UnitFlow
set_option maxHeartbeats 1000000

variable {a T t z R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem rhs_strip (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    Strip a T n true false (stripRhs l W) := by
  obtain ⟨hk,hp⟩ := h.strip_all ha ht n
  have hl := h.length.inv₀ (fun r => (zero_lt_one.trans_le (h.lower r)).ne')
  have hq : Strip a T n true false (stripJet (fun r => W r 0) 2) := by
    simpa using (h.strip_all ha ht (n+2)).1.jet (m := 2) (by omega)
  have hs : Strip a T n true false (stripJet (fun r => W r 0) 4) := by
    simpa [Nat.even_iff] using (h.strip_all ha ht (n+4)).1.jet (m := 4) (by omega)
  have hu := hp.scalar hl
  have h₁ := (hk.square.mul (hq.scalar (hl.pow 2))).scalar (continuous_const (y := (-(5/2):ℝ)))
  have h₂ := (hk.mul hu.square).scalar (continuous_const (y := (3:ℝ)))
  have h₃ := (hk.square.square.mul hk).scalar (continuous_const (y := (1/2:ℝ)))
  have h₄ := hk.scalar (continuous_const (y := (1/2:ℝ)))
  have h₅ := (h.arcA_strip ha ht n).mul hu
  refine ((hs.scalar (hl.pow 4).neg).add ((((h₁.sub h₂).sub h₃).add h₄).add h₅)).congr ?_
  intro r _ x _
  change -((l r)⁻¹)^4 * stripJet (fun r => W r 0) 4 r x +
    (-(5/2) * ((W r 0 x)^2 * (((l r)⁻¹)^2 * stripJet (fun r => W r 0) 2 r x)) -
      3*(W r 0 x * ((l r)⁻¹ * W r 1 x)^2) - 1/2*(((W r 0 x)^2)^2 * W r 0 x) +
      1/2*W r 0 x + arcA l W r x * ((l r)⁻¹ * W r 1 x)) =
    -((l r)⁻¹)^4 * stripJet (fun r => W r 0) 4 r x +
    (-(5/2)*(W r 0 x)^2 * (((l r)⁻¹)^2 * stripJet (fun r => W r 0) 2 r x) -
      3*W r 0 x*((l r)⁻¹ * W r 1 x)^2 - 1/2*(W r 0 x)^5 +
      1/2*W r 0 x + arcA l W r x * ((l r)⁻¹ * W r 1 x))
  ring

theorem rhs_jet_cont (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    ContinuousOn (Function.uncurry (stripJet (stripRhs l W) n)) (Icc a T ×ˢ Icc (0:ℝ) 1) :=
  ((h.rhs_strip ha ht n).jet (le_refl n)).base.cont

theorem jet_integral (ha : 0 < a) (ht : a ≤ T) (n : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    stripJet (fun r => W r 0) n T z - stripJet (fun r => W r 0) n a z =
      ∫ r in a..T, stripJet (stripRhs l W) n r z := by
  induction n generalizing z with
  | zero =>
    simpa only [stripJet_zero] using h.classical_integral ha ht hz
  | succ n ih =>
    have hd := arc_swap (h.rhs_jet_cont ha ht n) (h.rhs_jet_cont ha ht (n+1))
      ((h.rhs_strip ha ht (n+1)).has_jet (lt_add_one n)) ht hz
    have hw := h.space_deriv ha ht n
    have hs := (hw T ⟨ht,le_rfl⟩ z hz).sub (hw a ⟨le_rfl,ht⟩ z hz)
    have he := hd.congr (f₁ := stripJet (fun r => W r 0) n T - stripJet (fun r => W r 0) n a)
      (fun _ hx => ih hx) (ih hz)
    have hu := uniqueDiffOn_Icc_zero_one z hz
    exact (hs.derivWithin hu).symm.trans (he.derivWithin hu)

theorem jet_time (ht : 0 < t) (n : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => stripJet (fun r => W r 0) n r z)
      (stripJet (stripRhs l W) n t z) t := by
  have ha : 0 < t/2 := by positivity
  have h₀ : t/2 < t := by linarith
  have h₁ : t < t+1 := lt_add_one _
  let G := fun r => stripJet (stripRhs l W) n (max (t/2) (min r (t+1))) z
  have hc : Continuous G :=
    (h.rhs_jet_cont ha (h₀.trans h₁).le n).comp_continuous
      (f := fun r : ℝ => (max (t/2) (min r (t+1)),z)) (by fun_prop)
      (fun r => ⟨⟨le_max_left _ _,max_le (h₀.trans h₁).le (min_le_right _ _)⟩,hz⟩)
  have he (r : ℝ) (hr : r ∈ Icc (t/2) (t+1)) : G r = stripJet (stripRhs l W) n r z := by
    unfold G
    rw [min_eq_left hr.2,max_eq_right hr.1]
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (t/2) t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [← he t ⟨h₀.le,h₁.le⟩]
  apply (hd.add_const (stripJet (fun r => W r 0) n (t/2) z)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds h₀ h₁] with r hr
  rw [← sub_eq_iff_eq_add,h.jet_integral ha hr.1 n hz]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr.1] at hs
  exact (he s ⟨hs.1,hs.2.trans hr.2⟩).symm

#print axioms rhs_strip
#print axioms rhs_jet_cont
#print axioms jet_integral
#print axioms jet_time

end LengthGrowth.RotatingFront.Rows.Join.UnitFlow
