import Migration.Carrier.WaveFlow.NonlinearOperators

/-! # All time derivatives of both normalized residuals by simultaneous induction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
namespace Slow
open Frequency Time
namespace Patch
namespace Positive
variable {S : Patch} {d : Field} {ε : ℝ} (p : S.Positive d ε)
variable {n : ℕ}

/-- Full, unexpanded right sides of the two equations for the normalized fields. -/
def heightRHS (S : Patch) (d : Field) := value S.speed - value (S.vertical d)
def massRHS (S : Patch) (d : Field) := divField S.β (S.current d)

theorem height_rhs_regular (a : Regular p.domain n (value S.Y)) (c : Regular p.domain n (value S.V)) :
    Regular p.domain n (heightRHS S d) := by
  have h := p.ratio_regular a c
  have i := h.product (h.product (p.bend_regular a))
  have j := ((p.strain_regular a c).mul (p.slope_regular a)).scale
    (c:=fun z => 2*z.2.1*S.β z.2.2)
    ((contDiff_const.mul contDiff_snd.fst).mul (S.run.b.comp contDiff_snd.snd))
  apply ((j.sub i).sub (a.scale (contDiff_snd.fst.pow 2))).congr
  rintro ⟨⟨l,y,q⟩,x⟩ _ r _
  simp only [heightRHS,Pi.sub_apply,scale,timesOne,Pi.add_apply,Pi.mul_apply,value,
    vertical_value]
  ring

theorem mass_rhs_regular (a : Regular p.domain n (value S.Y)) (c : Regular p.domain n (value S.V)) :
    Regular p.domain n (massRHS S d) :=
  (p.current_regular a c).divField p.toRatio.current_small S.run.b

theorem linear_height (z : Space) (e : p.domain.inside z) (r : ℝ) (k : r<0) :
    linear (heightRHS S d) z r = value S.speed z r := by
  rcases z with ⟨⟨l,y,q⟩,x⟩
  let a := -(val (fxx (S.correction l q)) r x + val (S.correction l q).1 r x)
  have i := interior_subset e.2.2
  have b : HasDerivAt (fun h => val (S.speed (l,h,q)) r x) a 0 := by
    simp only [speed_value]
    apply (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add _).congr_deriv
    rw [one_mul]
  have v := p.toRatio.vertical_h (l:=l) e.1.le i k x
  have w : Axis.step.diff (heightRHS S d) ((l,0,q),x) r = a :=
    ((b.sub v).congr_deriv (sub_zero a)).deriv
  rw [linear,Pi.add_apply,Pi.add_apply,freeze,scale,freeze,Axis.move,w]
  simp only [heightRHS,Pi.sub_apply,value,p.toRatio.vertical_zero (l:=l) e.1.le i,
    speed_value,a,zero_mul,add_zero,sub_zero]

theorem evolves_height : Evolves p.domain (value S.Y) (linear (heightRHS S d)) := by
  rintro ⟨⟨l,y,q⟩,x⟩ e r k
  rw [p.linear_height _ e r k]
  exact S.height_time (e.1.le.trans p.le) (interior_subset e.2.2) _ k x

theorem evolves_mass : Evolves p.domain (value S.V) (linear (massRHS S d)) := by
  rintro ⟨⟨l,y,q⟩,x⟩ e r k
  have a := S.density_time (l:=l) (e.1.le.trans p.le) (interior_subset e.2.2) y k x
  have j := mass_error S.run.b p.toRatio.current_small e r
  rw [p.toRatio.density_remainder (l:=l) e.1.le e.2.2 _ k x,Time.error,Pi.sub_apply,
    Pi.sub_apply] at j
  apply a.differentiableAt.hasDerivAt.congr_deriv
  rw [massRHS]
  simp only [divField,Pi.add_apply,value_fast,scale,value] at j ⊢
  linear_combination -j

theorem bootstrap (n : ℕ) :
    Regular p.domain n (value S.Y) ∧ Regular p.domain n (value S.V) := by
  induction n with
  | zero => exact ⟨p.y_base,p.v_base⟩
  | succ n ih =>
    exact ⟨⟨p.y_base,_,(p.height_rhs_regular ih.1 ih.2).linear,p.evolves_height⟩,
      ⟨p.v_base,_,(p.mass_rhs_regular ih.1 ih.2).linear,p.evolves_mass⟩⟩

end Positive
end Patch
end Slow

end

/-! ## All fixed time derivatives of both exact normalized residuals on the closed past -/

section
namespace Slow
open Frequency Time
namespace Patch
namespace Positive
variable {S : Patch} {d : Field} {ε : ℝ} (p : S.Positive d ε)
variable {n : ℕ}

theorem smooth_height : ∀ n : ℕ, Regular p.domain n (heightRHS S d) :=
  fun n => p.height_rhs_regular (p.bootstrap n).1 (p.bootstrap n).2

theorem smooth_mass : ∀ n : ℕ, Regular p.domain n (massRHS S d) :=
  fun n => p.mass_rhs_regular (p.bootstrap n).1 (p.bootstrap n).2

theorem height_residual :
    Same p.domain (Time.error (heightRHS S d)) (value (S.vertical d)) := by
  intro z e r k
  have a (t : ℝ) (i : t<0) :
      Time.error (heightRHS S d) z t = value (S.vertical d) z t := by
    rw [Time.error,Pi.sub_apply,Pi.sub_apply,p.linear_height z e t i,
      heightRHS,Pi.sub_apply,Pi.sub_apply,sub_sub_cancel]
  rcases k.eq_or_lt with rfl|k
  · have b : Basic p.domain (value (S.vertical d)) := .wave 0 p.toRatio.vertical_small
    have u := (p.smooth_height 0).error.basic.past e (le_refl 0)
    have v := b.past e (le_refl 0)
    exact tendsto_nhds_unique_of_eventuallyEq (u.mono Iio_subset_Iic_self).tendsto
      (v.mono Iio_subset_Iic_self).tendsto (Eventually.mono self_mem_nhdsWithin a)
  exact a r k

theorem mass_residual :
    Same p.domain (Time.error (massRHS S d))
      (fun z r => massRem S.β (S.current d) z.1.1 z.1.2.1 z.1.2.2 r z.2) :=
  fun _ e r _ => Time.mass_error S.run.b p.toRatio.current_small e r

theorem normalized_bounds (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ z, p.domain.inside z → ∀ r : ℝ, r≤0 →
      |iteratedDerivWithin n (value (S.vertical d) z) (Iic 0) r| +
      |iteratedDerivWithin n (fun t =>
        massRem S.β (S.current d) z.1.1 z.1.2.1 z.1.2.2 t z.2) (Iic 0) r| ≤
        C * |z.1.1| * z.1.2.1^2 * decayFactor r := by
  obtain ⟨C,c,u⟩ := (p.smooth_height n).time_error
  obtain ⟨D,j,v⟩ := (p.smooth_mass n).time_error
  refine ⟨C+D,by positivity,fun z e r k => ?_⟩
  have w := add_le_add (u z e r k) (v z e r k)
  have i : r∈Iic 0 := k
  rw [iteratedDerivWithin_congr (s:=Iic 0) (n:=n) (fun _ h => p.height_residual z e _ h) i,
    iteratedDerivWithin_congr (s:=Iic 0) (n:=n) (fun _ h => p.mass_residual z e _ h) i] at w
  apply w.trans_eq
  ring

end Positive
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.evolves_height
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.evolves_mass
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.bootstrap
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.height_residual
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.normalized_bounds
