import Migration.Carrier.LongPeriod.NoncentralClasses

/-! # A fixed distance in centered frequency gives a fixed distance of the phase from one -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {η ρ : ℝ}

theorem nontrivial {x : ℝ} (p : 0 < |x|) (u : |x| ≤ 1/2) :
    0 < ‖Frequency.phase x - 1‖ := by
  apply norm_pos_iff.mpr
  intro e
  have w := sub_eq_zero.mp e
  rw [Frequency.phase,tone,Complex.exp_eq_one_iff] at w
  obtain ⟨i,h⟩ := w
  push_cast at h
  rw [mul_assoc] at h
  have z : (x:ℂ) = i :=
    mul_right_cancel₀ (show (2:ℂ) * π * Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) h
  have d : x = (i:ℝ) := Complex.ofReal_injective (by simpa using z)
  have b : |(i:ℝ)| < 1 := d ▸ (by linarith : |x| < 1)
  have a : |i| < 1 := by exact_mod_cast b
  have q := abs_lt.mp a
  have t : i = 0 := by omega
  simp [d,t] at p

theorem band_gap (v : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {N : ℤ}, ∀ i : Band N η,
      ρ ≤ ‖Frequency.phase (waveNo N i) - 1‖ := by
  let s := Icc (-(1/2):ℝ) (1/2) ∩ {x : ℝ | η ≤ |x|}
  have b {N} (i : Band N η) : waveNo N i ∈ s :=
    ⟨abs_le.mp (band i).1.bound,(band i).2⟩
  by_cases t : s.Nonempty
  · have k : IsCompact s := isCompact_Icc.inter_right
      (isClosed_le continuous_const continuous_id.abs)
    have c : Continuous (fun x : ℝ => ‖Frequency.phase x - 1‖) := by
      unfold Frequency.phase tone
      fun_prop
    obtain ⟨x,u,w⟩ := k.exists_isMinOn t c.continuousOn
    exact ⟨_,nontrivial (v.trans_le u.2) (abs_le.mpr u.1),fun i => w (b i)⟩
  exact ⟨1,zero_lt_one,fun i => (t ⟨_,b i⟩).elim⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.nontrivial
#print axioms MigrationGeometry.Carrier.LongPeriod.band_gap
