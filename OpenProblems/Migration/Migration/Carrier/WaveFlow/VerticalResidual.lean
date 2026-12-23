import Migration.Carrier.WaveFlow.LeadingDerivatives

/-! # Quadratic decay of the actual normalized height residual -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable {S : Patch} {l h q : ℝ}

variable {d F : Field} {ε : ℝ}

theorem square_value (d F : Field) (z : Point) (r x : ℝ) :
    val (square d F z) r x = (1+val (d z) r x)^2 * val (F z) r x := by
  simp only [val,square,view_plusOne]
  ring

theorem speed_value (S : Patch) (l h q r x : ℝ) :
    val (S.speed (l,h,q)) r x =
      -(1+val (S.data l q 2) r x)^2 * val (S.data l q 1) r x +
      h * (-(val (fxx (S.correction l q)) r x + val (S.correction l q).1 r x)) := by
  rw [speed,val,map_sub,map_neg,Graph.sc_view,linearField,map_add]
  have g := square_value (S.baseField S.A.d) (S.baseField (pxx S.A.H)) (l,h,q) r x
  unfold val at g
  rw [g,neg_mul,mul_neg,sub_eq_add_neg]
  rfl

theorem vertical_value (S : Patch) (d : Field) (l h q r x : ℝ) :
    val (S.vertical d (l,h,q)) r x = val (S.speed (l,h,q)) r x +
      (1+val (d (l,h,q)) r x)^2 * val (S.bend (l,h,q)) r x +
      h * (h*val (S.Y (l,h,q)) r x -
        2*S.β q*val (strain d (l,h,q)) r x*val (S.slope (l,h,q)) r x) := by
  rw [←square_value]
  simp only [val,vertical,map_add,map_sub,Graph.sc_view,view_times]
  ring

theorem source_value (S : Patch) (l q r x : ℝ) :
    val (S.data l q 6) r x = 2*S.β q*val (S.A.strain (S.amp l q)) r x *
      val (px S.A.H (S.amp l q)) r x := by
  change val ((2*S.β q) • times (S.A.strain (S.amp l q))
    (px S.A.H (S.amp l q))) r x = _
  rw [val,Graph.sc_view,view_times,mul_assoc (2*S.β q)]
  rfl

namespace Ratio
variable (p : S.Ratio d ε)
include p

theorem vertical_zero (hl : |l|≤ε) (hq : q∈S.K) (r x : ℝ) :
    val (S.vertical d (l,0,q)) r x = 0 := by
  rw [vertical_value,speed_value,p.ratio_zero hl hq,bend_zero,
    show pxx S.A.H (S.amp l q) = S.data l q 1 from rfl]
  ring

theorem vertical_h (hl : |l|≤ε) (hq : q∈S.K) (hr : r<0) (x : ℝ) :
    HasDerivAt (fun h => val (S.vertical d (l,h,q)) r x) 0 0 := by
  have a := hl.trans p.le
  have hY := (val_h (S.Y_small.smooth l a 0 (by simp) q hq) r x).differentiableAt
  have hB := (val_h ((strain_small p.small).smooth l hl 0 (by simp) q hq) r x).differentiableAt
  have hp := (S.slope_h a hq r x).differentiableAt
  have w := ((hasDerivAt_id' (0:ℝ)).differentiableAt.mul hY).sub
    ((hB.const_mul (2*S.β q)).mul hp)
  have b := (((p.ratio_h hl hq r x).const_add 1).pow 2).mul (S.bend_h a hq r x)
  simp only [vertical_value,speed_value]
  refine (increment (((((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _)).add b) w).congr_deriv ?_
  have e := (S.solves a hq).vertical hr x
  rw [(height_r _ hr x).deriv,S.source_value] at e
  norm_num only [p.ratio_zero hl hq,p.strain_zero hl hq,bend_zero,slope_zero,
    show pxx S.A.H (S.amp l q) = S.data l q 1 from rfl,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
  linear_combination e

end Ratio
end Patch
end Slow

end

/-! ## The vertical equation with the true time derivative and a quadratic error -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable (S : Patch) {l h q : ℝ}

theorem height_time (hl : |l|≤S.δ) (hq : q∈S.K) (h : ℝ) (hr : r<0) (x : ℝ) :
    HasDerivAt (fun s => val (S.Y (l,h,q)) s x) (val (S.speed (l,h,q)) r x) r := by
  have a := (S.valid hl hq).1
  have i := a.1.vertical_time hr x
  have j : deriv (P (S.amp l q) (S.A.H (S.amp l q)) r) =
      val (px S.A.H (S.amp l q)) r :=
    funext fun z => (S.A.first_x _ hr.le z).deriv
  rw [j,(S.A.second_x _ hr.le x).deriv,←S.A.strain_value a hr.le x,S.A.D_square] at i
  rw [speed_value]
  simp only [Y,corrected,baseField,linearField,val,map_add,Graph.sc_view]
  exact i.add ((height_r (S.correction l q) hr x).const_mul h)

namespace Ratio
variable {S} {d : Field} {ε : ℝ} (p : S.Ratio d ε)
include p

theorem height_remainder (hl : |l|≤ε) (hq : q∈S.K) (h : ℝ) (hr : r<0) (x : ℝ) :
    val (rem (S.vertical d) l h q) r x = val (S.vertical d (l,h,q)) r x := by
  have v := p.vertical_zero hl hq r x
  have w := (val_h (p.vertical_small.smooth l hl 0 (by simp) q hq) r x).unique
    (p.vertical_h hl hq hr x)
  simp only [val] at v w
  rw [rem,val,map_sub,map_sub,Graph.sc_view,v,w,mul_zero,sub_zero,sub_zero]
  rfl

theorem vertical_bound :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε → ∀ h : ℝ, |h|≤1 → ∀ q ∈ S.K, ∀ r : ℝ, r<0 → ∀ x,
      |deriv (fun s => val (S.Y (l,h,q)) s x) r +
        (1+val (d (l,h,q)) r x)^2 * val (S.bend (l,h,q)) r x -
        2*h*S.β q*val (strain d (l,h,q)) r x*val (S.slope (l,h,q)) r x +
        h^2*val (S.Y (l,h,q)) r x| ≤ C * |l| * h^2*decayFactor r := by
  obtain ⟨C,b,g⟩ := p.vertical_small.remainder S.run.compact p.pos
  refine ⟨C,b,fun l hl h hh q hq r hr x => ?_⟩
  have a := (g l hl h hh q hq r hr.le x).1
  rw [p.height_remainder hl hq h hr x,vertical_value] at a
  rw [(S.height_time (hl.trans p.le) hq h hr x).deriv]
  convert a using 2
  ring

end Ratio
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.vertical_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.vertical_h
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.height_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.vertical_bound
