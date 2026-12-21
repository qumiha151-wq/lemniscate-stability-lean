import Migration.Carrier.EmbeddedPeriod

/-! # Passing the approximation and its chord bound to a single macroscopic period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {n : ℕ} {C η m : ℝ}

theorem normalize_eq (n : ℕ) (X : ℝ → ℂ) (s : ℝ) :
    normalize n X s = ((((n:ℝ)*drift)⁻¹ : ℝ):ℂ) * X ((n:ℝ)*s) := by
  simp only [Repeat.normalize,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem fit_near (f : Chord.Fit U V X n C η) :
    Near (normalize n X) U (C/((n:ℝ)*drift)) := by
  have a := f.pos
  have j := mul_pos a drift_pos
  refine Near.of_same fun x _ => ?_
  have k := f.position ((n:ℝ)*x)
  rw [mul_div_cancel_left₀ _ a.ne'] at k
  rw [dist_eq_norm,normalize_eq,
    show ((((n:ℝ)*drift)⁻¹ : ℝ):ℂ) * X (n*x) - U x =
      ((((n:ℝ)*drift)⁻¹ : ℝ):ℂ) * (X (n*x) - (((n:ℝ)*drift : ℝ):ℂ) * U x) by
        rw [mul_sub,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ j.ne',
          Complex.ofReal_one,one_mul],
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr j),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left k (inv_pos.mpr j).le

theorem fit_per (f : Chord.Fit U V X n C η) :
    Function.Periodic (normalize n X) (2*π) := by
  intro s
  rw [normalize_eq,normalize_eq,show (n:ℝ)*(s+2*π) = n*s+2*(n*π) by ring,f.per]

theorem normalize_chord (p : 0 < (n:ℝ)) (h : Chord.Separation X n m) :
    Chord.Separation (normalize n X) 1 (m/drift) := by
  intro s t ht
  rw [one_mul] at ht
  have k := h (n*s) (n*t) ⟨mul_nonneg p.le ht.1,mul_le_mul_of_nonneg_left ht.2 p.le⟩
  rw [normalize_eq,normalize_eq,← mul_sub,mul_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mul_pos p drift_pos)),le_inv_mul_iff₀ (mul_pos p drift_pos)]
  apply le_trans _ k
  have a := drift_pos
  apply le_of_eq
  field_simp

theorem normalize_smooth (n : ℕ) (d : ContDiff ℝ 1 X) : ContDiff ℝ 1 (normalize n X) :=
  contDiff_const.mul (d.comp (contDiff_const.mul contDiff_id))

theorem fit_embedded (f : Chord.Fit U V X n C η) (d : ContDiff ℝ 1 X)
    (p : 0 < m) (h : Chord.Separation X n m) : Embedded (normalize n X) :=
  ⟨fit_per f,normalize_smooth _ d,_,div_pos p drift_pos,normalize_chord f.pos h⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.fit_near
#print axioms MigrationGeometry.Carrier.Gap.fit_embedded
