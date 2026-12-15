import Migration.HalfEmission
import Migration.HalfMaximum
import Migration.HalfCoefficient
import Migration.HalfScalar

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {a b v r M : ℝ} {z g : ℝ → ℝ → ℝ}

/-- Estimate from the midpoint of each elapsed interval. The differentiated
field never needs an integrable bound at launch. -/
theorem EnergyPath.half_window (p : EnergyPath a b z g M) (hr : 3 ≤ r)
    (small : b-a ≤ span r) (forcing : ∀ t ∈ Ioo a b, Dominated r (z t) (g t))
    (av : a < v) (vb : v ≤ b) {J : ℝ} (jp : 0 ≤ J)
    (bound : ∀ t ∈ Icc a b, ∀ x, weighted a z t x ≤ J) (y : ℝ) :
    weighted a z v y ≤ max (36/25*M + 7/30*J) (96/125*M + 41/75*J) := by
  have rp : 0 < r := by linarith
  have ht := sub_pos.mpr av
  have short := (sub_le_sub vb (le_refl a)).trans small
  let l := a+(v-a)/2
  have al : a ≤ l := le_add_of_nonneg_right (half_pos ht).le
  have lv : l < v := by unfold l; linarith
  have len : v-l = (v-a)/2 := by unfold l; ring
  have sz : v-l < (1/25:ℝ)^4 :=
    (sub_le_sub_left al v).trans_lt (short.trans_lt (span_small hr))
  have ep := eighth_pos ht
  have rate := span_rate rp ht short
  have cost (s : ℝ) (hs : s ∈ Ioo l v) (x : ℝ) :
      |g s x| ≤ 27*r^2*J/eighth (v-a)^5 := by
    have st : s ∈ Ioo a b := ⟨al.trans_lt hs.1, hs.2.trans_le vb⟩
    have cp := Ioo_subset_Icc_self st
    have mid : (v-a)/2 ≤ s-a := by have h := hs.1; unfold l at h; linarith
    obtain ⟨lo,hi⟩ := weighted_half av mid (bound s cp)
    exact (forcing s st).cost (p.smooth s cp) rp ep jp rate lo hi x
  have lo := p.local_estimate al vb lv sz (by positivity : 0 ≤ 27*r^2*J/eighth (v-a)^5) cost
    (by decide : 0 < 4) kernel_zero (by norm_num) (by norm_num) y
  have hi := p.local_estimate al vb lv sz (by positivity : 0 ≤ 27*r^2*J/eighth (v-a)^5) cost
    (by decide : 2 < 4) kernel_two (by norm_num) (by norm_num) y
  rw [len,iteratedDeriv_zero,show 2*0+1=1 by decide,pow_one] at lo
  rw [len] at hi
  exact max_le_max
    ((mul_le_mul_of_nonneg_right lo ep.le).trans (zero_estimate rp ht short jp p.nonneg))
    ((mul_le_mul_of_nonneg_right hi (pow_pos ep 5).le).trans
      (second_estimate rp ht short jp p.nonneg))

theorem EnergyPath.smoothing (p : EnergyPath a b z g M) (hr : 3 ≤ r)
    (small : b-a ≤ span r) (forcing : ∀ t ∈ Ioo a b, Dominated r (z t) (g t))
    (v : ℝ) (hv : v ∈ Icc a b) (x : ℝ) :
    |z v x| * eighth (v-a) ≤ 2*M ∧
    |iteratedDeriv 2 (z v) x| * eighth (v-a)^5 ≤ 2*M := by
  obtain ⟨t,ht,y,_,top⟩ := p.maximizer (hv.1.trans hv.2)
  apply max_le_iff.mp
  apply (top v hv x).trans
  have nn := p.nonneg
  by_contra! bad
  have at' : a < t := ht.1.lt_of_ne (by
    rintro rfl
    rw [weighted_zero] at bad
    linarith)
  have h := p.half_window hr small forcing at' ht.2 (by linarith) top y
  rcases le_max_iff.mp h with h|h <;> linarith

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.EnergyPath.half_window
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.EnergyPath.smoothing
