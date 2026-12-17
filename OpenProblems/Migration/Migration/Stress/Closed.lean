import Migration.Stress.Interval
import Migration.Stress.Corrector
import Migration.Stress.Loop
import Migration.Stress.Virial

/-! Three inequalities in a single dimensionless parameter. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- Three competing lower bounds. The cubic is concave on the short
interval where the other two bounds alone do not suffice. -/
theorem envelope {b : ℝ} (hi : b^3 < 1/4)
    (lo : (1-b)^2 < 2/3) : 1/12 ≤ b*(1-b)^2 := by
  have h₁ : 1/6 ≤ b := by nlinarith only [lo,sq_nonneg (b-1/6)]
  have h₂ : b ≤ 7/11 := by
    by_contra! bad
    have hd := pow_le_pow_left₀ (show (0:ℝ) ≤ 7/11 by norm_num) bad.le 3
    linarith only [hi,hd]
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    (show 0 ≤ 2-1/6-7/11-b by linarith only [h₂])
  linarith only [h₁,h₂,h₃]

/-- This algebraic lemma is independent of the geometric source of the
three inequalities. It uses no division by the dissipation or energy. -/
theorem close_bounds {M L E D : ℝ} (hm : 0 ≤ M) (hl : 0 < L)
    (he : 0 ≤ E) (hd : 0 ≤ D)
    (vir : 36*E^2 ≤ L^3*D)
    (per : L*M^3 ≤ 6*E*M + 4*L*Real.sqrt (E*D))
    (pt : L*M^2/2 ≤ 3*E + Real.sqrt (L^3/12)*Real.sqrt D) :
    M^6 ≤ 24*E*D := by
  by_contra! bad
  have mp : 0 < M := lt_of_le_of_ne hm (by
    intro z
    rw [← z,zero_pow (by decide : 6 ≠ 0)] at bad
    exact (not_lt.mpr (by positivity)) bad)
  let b := 6*E/(L*M^2)
  have ident : b*(L*M^2) = 6*E := div_mul_cancel₀ _ (by positivity)
  have hi : b^3 < 1/4 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (L*M^2)^3 by positivity)
    rw [← mul_pow,ident]
    linarith only [mul_le_mul_of_nonneg_left vir he,
      mul_lt_mul_of_pos_left bad (pow_pos hl 3)]
  have bg : b < 1 := by
    by_contra! w
    linarith only [hi,pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) w 3]
  have bp := sub_pos.mpr bg
  have lo : (1-b)^2 < 2/3 := by
    have q : (1-b)*(L*M^3) ≤ 4*L*Real.sqrt (E*D) := by
      linarith only [per,congrArg (fun t => t*M) ident]
    have z := pow_le_pow_left₀ (by positivity) q 2
    rw [mul_pow,mul_pow (4*L),Real.sq_sqrt (by positivity)] at z
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (L*M^3)^2 by positivity)
    linarith only [z,mul_lt_mul_of_pos_left bad (sq_pos_of_pos hl)]
  have q : (1-b)*(L*M^2) ≤ 2*(Real.sqrt (L^3/12)*Real.sqrt D) := by
    linarith only [pt,ident]
  have w := pow_le_pow_left₀ (by positivity) q 2
  rw [mul_pow,mul_pow (2:ℝ),mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),
    Real.sq_sqrt hd] at w
  have z := mul_le_mul_of_nonneg_left w he
  have b' : b*(1-b)^2*M^6 ≤ 2*E*D := by
    apply le_of_mul_le_mul_left _ (pow_pos hl 3)
    linarith only [z,congrArg (fun t => t*((1-b)^2*(L*M^2)^2)) ident]
  linarith only [b',bad,mul_le_mul_of_nonneg_right (envelope hi lo)
    (show 0 ≤ M^6 by positivity)]

end

section

open Real MeasureTheory
open scoped Interval

namespace Loop
variable {p : Jet} {L : ℝ} (h : Loop p L)
include h

/-- Every closed plane curve, without any smallness or sign assumption. -/
theorem closed_peak {x M : ℝ} (hx : x ∈ Icc 0 L)
    (hm : ∀ s ∈ Icc 0 L, |p.k s| ≤ M) (hp : |p.k x| = M) :
    M^6 ≤ 24*p.energy L*p.diss L := by
  refine close_bounds (hp ▸ abs_nonneg _) h.pos h.E h.D h.virial36
    (p.periodic_peak h.pos hx h.k0 h.dk0 hm hp) ?_
  rw [← hp]
  linarith only [h.point_stress_bound x,mul_le_mul_of_nonneg_left (p.point x) h.pos.le]

theorem representative (s : ℝ) : ∃ x ∈ Icc 0 L, p.k x = p.k s := by
  let n : ℤ := ⌊s/L⌋
  have a : (n:ℝ)*L ≤ s := (le_div_iff₀ h.pos).mp (Int.floor_le (s/L))
  have b : s < ((n:ℝ)+1)*L := (div_lt_iff₀ h.pos).mp (Int.lt_floor_add_one (s/L))
  refine ⟨s-n • L,?_,h.period.sub_zsmul_eq n⟩
  rw [zsmul_eq_mul]
  exact ⟨sub_nonneg.mpr a,by linarith only [b]⟩

theorem closed (s : ℝ) : |p.k s|^6 ≤ 24*p.energy L*p.diss L := by
  obtain ⟨x,hx,hm⟩ := h.peak
  obtain ⟨y,hy,e⟩ := h.representative s
  rw [← e]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hm y hy) 6).trans (h.closed_peak hx hm rfl)

/-- The same bound for a scalar upper envelope chosen as the actual
maximum. No continuity assumption on the location of the peak is required. -/
theorem max_le {m : ℝ} (hm : IsGreatest (Set.range (fun s => |p.k s|)) m) :
    m^6 ≤ 24*p.energy L*p.diss L := by
  obtain ⟨s,rfl⟩ := hm.1
  exact h.closed s

theorem max_exists : ∃ m, IsGreatest (Set.range (fun s => |p.k s|)) m := by
  obtain ⟨x,_,hm⟩ := h.peak
  refine ⟨|p.k x|,⟨x,rfl⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  obtain ⟨y,hy,e⟩ := h.representative s
  change |p.k s| ≤ _
  rw [← e]
  exact hm y hy

end Loop

end

end MigrationGeometry.Stress
