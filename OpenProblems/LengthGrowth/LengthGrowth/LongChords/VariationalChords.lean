import LengthGrowth.LongChords.LiftedMeans

/-! # Large-scale chords on normal free elastic flows -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}

def meanChord (Y : ClosedFrenetCurve) (d : ℝ) :=
  ∫ s in 0..Y.period,‖Y.curve (s+d)-Y.curve s‖/d

theorem coordX : unitTest Complex.reCLM := fun z => Complex.abs_re_le_norm z
theorem coordY : unitTest Complex.imCLM := fun z => Complex.abs_im_le_norm z

theorem sum_coordinates (Y : ClosedFrenetCurve) (v : 0<d) :
    meanChord Y d≤mean Y.period d (projection Complex.reCLM Y.curve)+
      mean Y.period d (projection Complex.imCLM Y.curve) := by
  have c : Continuous Y.curve := continuous_iff_continuousAt.mpr (fun s => (Y.curve_deriv s).continuousAt)
  have t₁ := (cont (unit_projection Y coordX).continuous d).intervalIntegrable 0 Y.period (μ:=volume)
  have t₂ := (cont (unit_projection Y coordY).continuous d).intervalIntegrable 0 Y.period (μ:=volume)
  rw [mean,mean,←intervalIntegral.integral_add t₁ t₂]
  apply intervalIntegral.integral_mono_on Y.period_pos.le (by apply Continuous.intervalIntegrable;fun_prop)
    (t₁.add t₂)
  intro s _
  simp only [diff,projection,←add_div]
  apply div_le_div_of_nonneg_right _ v.le
  exact Complex.norm_le_abs_re_add_abs_im (Y.curve (s+d)-Y.curve s)

theorem chord_positive (Y : ClosedFrenetCurve) (v : 0<d) : 0≤meanChord Y d :=
  intervalIntegral.integral_nonneg Y.period_pos.le (fun _ _ => div_nonneg (norm_nonneg _) v.le)

def factor (H : ℝ) := H^((2:ℝ)/3)

theorem factor_ge (b : 1≤H) : 1≤factor H :=
  Real.one_le_rpow b (by norm_num)

theorem factor_cube (b : 0<H) : factor H^3=H^2 := by
  unfold factor
  rw [←Real.rpow_mul_natCast b.le]
  norm_num

theorem scale_match (p : 0<T) (b : 0<H) :
    (1/√T)*(H*fourthRoot T)^2=factor H^3 := by
  rw [factor_cube b,mul_pow,fourthRoot_sq]
  have n := Real.sqrt_pos.mpr p
  field_simp

end Variation

end

/-! ## The mean chord on an arbitrary finite horizon -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}

def chordConstant : ℝ := 200000000*exp 4+8
theorem constant_pos : 0<chordConstant := by unfold chordConstant;positivity

theorem chord_combine {A B C D : ℝ} (v : 0≤A) (e : 1≤q)
    (g : D≤A+4*B)
    (i : q^2*C ≤ 2*(exp 4*(6*q^2*A+100000000*q*B)+q*D)) :
    C≤chordConstant*(A+B/q) := by
  have p : 0<q := by linarith
  have j := mul_le_mul_of_nonneg_left g p.le
  have k := mul_le_mul_of_nonneg_right e (mul_nonneg p.le v)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
  rw [show q^2*(chordConstant*(A+B/q))=chordConstant*(q^2*A+q*B) by field_simp]
  unfold chordConstant
  linarith only [i,j,k,show 0≤exp 4*q^2*A by positivity,show 0≤q^2*A by positivity]

theorem upperRecord.chord (b : upperRecord X T R) (hf : X.IsNormalFEF)
    (p : 0<T) (h : 1≤H) :
    meanChord (X.regularPositionAt p.le).closedFrenetCurve (H*fourthRoot T)≤
      chordConstant*(X.length 0+R*fourthRoot T/factor H) := by
  let P := X.regularPositionAt p.le
  let r := fourthRoot T
  let q := factor H
  have n : 1≤q := factor_ge h
  have a := fourthRoot_pos p
  have j : 0<H := zero_lt_one.trans_le h
  have o : 0<1/√T := by positivity
  have v : 0<H*r := mul_pos j a
  have d (l : ℂ →L[ℝ] ℝ) (m : unitTest l) :
      q^2*mean P.length (H*r) (projection l P.closedFrenetCurve.curve)≤
        exp 4*(6*q^2*X.length 0+100000000*q*(R*r))+q*X.length T := by
    have i := (winner P l q o).mean_cost (zero_lt_one.trans_le n) v (scale_match p j)
    rw [←mul_assoc (100000000*q) R r]
    exact i.trans (add_le_add_left (b.terminal hf m n p) _)
  apply chord_combine (X.length_nonneg 0) n
    ((b.length hf p.le le_rfl).trans_eq (by rw [mul_assoc]))
  have e := mul_le_mul_of_nonneg_left (sum_coordinates P.closedFrenetCurve v) (sq_nonneg q)
  rw [P.closedFrenetCurve_period,mul_add] at e
  exact e.trans ((add_le_add (d _ coordX) (d _ coordY)).trans_eq (two_mul _).symm)

theorem variational_chords (hf : X.IsNormalFEF) (p : 0<T) (h : 1≤H) :
    meanChord (X.regularPositionAt p.le).closedFrenetCurve (H*fourthRoot T)≤
      chordConstant*(X.length 0+recordEnergy X T*fourthRoot T/factor H) :=
  (record_at X T).chord hf p h

end Variation

end

/-! ## Decay of the normalized mean along diverging intrinsic scales -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}

def normalizedMean (X : ForwardImmersion) (t h : ℝ) :=
  if p : 0<t then
    meanChord (X.regularPositionAt p.le).closedFrenetCurve (h*fourthRoot t)/X.length t
  else 0

theorem normalized_limit (hf : X.IsNormalFEF) (t h : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) (hh : Tendsto h atTop atTop)
    (hL : Tendsto (fun n => X.length (t n)) atTop atTop)
    (p : 0<c) (b : ∀ᶠ n in atTop,
      c*recordEnergy X (t n)*fourthRoot (t n)≤X.length (t n)) :
    Tendsto (fun n => normalizedMean X (t n) (h n)) atTop (𝓝 0) := by
  have r : Tendsto (fun n => factor (h n)) atTop atTop :=
    (tendsto_rpow_atTop (show 0<(2:ℝ)/3 by norm_num)).comp hh
  have y : Tendsto (fun n => chordConstant*(X.length 0 / X.length (t n)+(1/c)/factor (h n)))
      atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using
      ((hL.const_div_atTop (X.length 0)).add (r.const_div_atTop (1/c))).const_mul chordConstant
  apply squeeze_zero' _ _ y
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hh.eventually (eventually_gt_atTop 0)] with n hn en
    rw [normalizedMean,dif_pos hn]
    exact div_nonneg (chord_positive _ (mul_pos en (fourthRoot_pos hn))) (X.length_nonneg _)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hh.eventually (eventually_ge_atTop 1),b] with n hn en i
  rw [normalizedMean,dif_pos hn]
  have l := X.length_pos hn.le
  have o : 0<factor (h n) := zero_lt_one.trans_le (factor_ge en)
  apply (div_le_div_of_nonneg_right (variational_chords hf hn en) l.le).trans
  rw [mul_div_assoc,add_div]
  apply mul_le_mul_of_nonneg_left _ constant_pos.le
  apply add_le_add_right
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ o.le
  rw [div_le_div_iff₀ l p]
  linarith only [i]

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.sum_coordinates
#print axioms LengthGrowth.LongChords.Variation.scale_match
#print axioms LengthGrowth.LongChords.Variation.variational_chords
#print axioms LengthGrowth.LongChords.Variation.normalized_limit
