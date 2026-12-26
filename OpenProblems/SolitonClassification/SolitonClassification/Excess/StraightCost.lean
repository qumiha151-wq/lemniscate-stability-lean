import SolitonClassification.Excess.RadialProjection
import SolitonClassification.Spiral.RotatingPeak

/-! # The radial chord loses at most a constant divided by the cubic-root scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

namespace Departure
variable (w : Arc L A q K)

theorem launch_loss :
    deficit w (L^3)≤(w.error*L^3)^2*L^3 := by
  let v := fun t => t-(vec w.x t).re
  let M := (w.error*L^3)^2
  have e := Ray.envelope_diff (f:=v) (g:=fun t => M*t) (zero_le_one.trans w.box.S) (by
    intro t h
    have k : HasDerivAt (fun s => (vec w.x s).re) (dir w.x t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (vec_d _ _)
    refine ⟨_,_,(hasDerivAt_id' _).sub k,hasDerivAt_const_mul _,?_⟩
    have p := pow_le_pow_left₀ (abs_nonneg _) (w.angle_early h) 2
    rw [sq_abs] at p
    rw [dir,Ray.unitDir,Complex.exp_ofReal_mul_I_re,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    unfold M
    linarith only [p,one_sub_sq_div_two_le_cos (x:=angle w.x t),
      sq_nonneg (w.error*L^3)])
  simp only [v,M,w.zero,Complex.zero_re,mul_zero,sub_zero] at e
  unfold deficit
  linarith only [(abs_le.mp e).2,Complex.re_le_norm (vec w.x (L^3))]

theorem total :
    w.R*deficit w (w.R^3) ≤
      (w.R^2*w.error)^2*(L^3)^3+800*q^2+8*(w.R^2*spread w)^2 := by
  have u := w.pos
  have g : 1≤w.R^3 := one_le_pow₀ w.rn
  have h : w.R*(w.error*L^3)^2*L^3≤(w.R^2*w.error)^2*(L^3)^3 := by
    have a := w.box.one
    linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0≤w.R*w.error^2*L^9)]
  have k := mul_le_mul_of_nonneg_left (tail w) u.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ u.ne'] at k
  linarith only [k,h,mul_le_mul_of_nonneg_left (launch_loss w) u.le]
end Departure

end

/-! ## A uniform bound for the full chord defect of constructed arcs -/

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

variable {d : Family L A q K a b} {n : ℕ}
namespace Departure

theorem scaled_error (d : Family L A q K a b) :
    ∀ᶠ n in atTop, (d.arc n).R^2*(d.arc n).error≤b*ratioCap L*K ∧
      (d.arc n).R^2*spread (d.arc n)≤5*(b*ratioCap L*K)+33*b := by
  obtain ⟨p,g,_⟩ := d.inlet
  have h := d.far g
  filter_upwards [h.ratio g.spin_pos,h.pitch_pos g.spin_pos] with n i t
  let f := d.arc n
  have y : f.b*f.R^2≤b := (d.trip n).speed.2
  have j := ratioCap_pos L
  have k := f.box.factor
  have e : f.R^2*f.error≤b*ratioCap L*K := by
    change f.size≤f.b*ratioCap L at i
    unfold Arc.error
    linarith only [mul_le_mul_of_nonneg_right i (by positivity : 0≤f.R^2*K),
      mul_le_mul_of_nonneg_right y (by positivity : 0≤ratioCap L*K)]
  refine ⟨e,?_⟩
  change f.R^2*spread f≤_
  unfold spread
  rw [abs_of_pos t]
  linarith only [e,y]

/-- Physical arclength minus chord length on the entire radial piece
is bounded by a constant times 1/R, where the arclength itself is R³. -/
theorem radial_chord (d : Family L A q K a b) :
    ∃ M : ℝ, 0≤M ∧ ∀ᶠ n in atTop,
      (d.arc n).R^3-‖vec (d.arc n).x ((d.arc n).R^3)‖≤M/(d.arc n).R := by
  let U := b*ratioCap L*K
  let V := 5*U+33*b
  have l := (d.arc 0).box.one
  refine ⟨U^2*(L^3)^3+800*q^2+8*V^2,by positivity,?_⟩
  filter_upwards [scaled_error d] with n h
  let f := d.arc n
  have g := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) f.error0) h.1 2
  have v := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (spread_nn f)) h.2 2
  have r := total f
  change deficit f (f.R^3)≤_/f.R
  rw [le_div_iff₀ f.pos]
  unfold V U
  linarith only [r,mul_le_mul_of_nonneg_right g (by positivity : 0≤(L^3)^3),v]
end Departure

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Departure.launch_loss
#print axioms ClosedSimilarity.Limits.Excess.Departure.total
#print axioms ClosedSimilarity.Limits.Excess.Departure.radial_chord
