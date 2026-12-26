import LengthGrowth.LongChords.ChargeFlux
import LengthGrowth.ActualFlow.PhysicalStressMass

/-! # Pointwise absorption and a time-dependent upper support -/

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

theorem density_pos (Y : ClosedFrenetCurve) (n : 0≤L) (s : ℝ) : 0≤density Y L s :=
  add_nonneg (by positivity) n

theorem force_young (n : 0≤L) (h : 0<d) (k j F z S : ℝ)
    (e : k^2/2≤S) (p : |j|≤S) :
    forcing L z k j F≤ -(z^2*F^2)/2+10*S* |z| * |F| +
      4*L^2*((k^2/2+L)*z^2+1)+(k^2/d+d*F^2) := by
  have c₁ : L*k*z^2*F≤z^2*F^2/4+L^2*k^2*z^2 := by
    linarith only [sq_nonneg (z*F-2*L*k*z)]
  have c₂ : 2*L* |z| * |F|≤z^2*F^2/4+4*L^2 := by
    linarith only [sq_nonneg (|z| * |F| -4*L),
      show (|z| * |F|)^2=z^2*F^2 by rw [mul_pow,sq_abs,sq_abs]]
  have c₃ : 2* |k| * |F|≤k^2/d+d*F^2 := by
    field_simp
    linarith only [sq_nonneg (|k| -d* |F|),sq_abs k,
      show (d* |F|)^2=d^2*F^2 by rw [mul_pow,sq_abs]]
  have c₄ := mul_le_mul_of_nonneg_right (show 3*k^2+4* |j|≤10*S by linarith only [e,p])
    (show 0≤|z| * |F| by positivity)
  unfold forcing
  linarith only [c₁,c₂,c₃,c₄,show 0≤L^2*k^2*z^2 by positivity,show 0≤L^3*z^2 by positivity]

theorem stress_scale (Y : ClosedFrenetCurve) (h : 0<d) :
    Y.stressMass≤3*Y.energy+2*(Y.period/d+d^2*Y.dissipation) := by
  let b := Y.period/d
  let c := d^2*Y.dissipation
  have b₀ : 0≤b := div_nonneg Y.period_pos.le h.le
  have c₀ : 0≤c := mul_nonneg (sq_nonneg _)
    (intervalIntegral.integral_nonneg Y.period_pos.le (fun _ _ => sq_nonneg _))
  have u : b^2*c=Y.period^2*Y.dissipation := by unfold b c;field_simp
  have a := Y.stressMass_excess_cube
  rw [mul_assoc 27,←u] at a
  have j : b^2*c≤(b+c)^3 := by
    rw [pow_succ _ 2]
    gcongr <;> linarith only [b₀,c₀]
  have k : max 0 (Y.stressMass-3*Y.energy)≤2*(b+c) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    linarith only [a,j,show 0≤(b+c)^3 by positivity]
  change _≤3*Y.energy+2*(b+c)
  linarith only [k,le_max_right 0 (Y.stressMass-3*Y.energy)]

end Variation

end

/-! ## The integrated differential inequality on one slice -/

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

def mismatch (Y : ClosedFrenetCurve) (L : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  density Y L x*u x^2

theorem mismatch_cont (Y : ClosedFrenetCurve) (L : ℝ) (c : Continuous u) :
    Continuous (mismatch Y L u) := (density_cont Y L).mul (c.pow _)

theorem Control.preliminary (c : Control Y q L u) (n : 0≤L) (h : 0<d) :
    (∫ s in 0..Y.period,intrinsicRate Y L u s)≤
      -(∫ s in 0..Y.period, loss u Y.force s)/2+
      (∫ s in 0..Y.period,cross Y u s)+
      4*L^2*((∫ s in 0..Y.period,mismatch Y L u s)+Y.period)+
      (2*Y.energy/d+d*Y.dissipation) := by
  let p := Y.period
  have w := c.lip.continuous
  have c₁ : IntervalIntegrable (fun s => -(loss u Y.force s)/2) volume 0 p :=
    ((loss_cont w Y.force_continuous).intervalIntegrable _ _).neg.div_const _
  have c₂ := (cross_cont Y w).intervalIntegrable 0 p (μ:=volume)
  have c₃ := (mismatch_cont Y L w).intervalIntegrable 0 p (μ:=volume)
  have c₄ : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 p := intervalIntegrable_const
  have c₅ : IntervalIntegrable (fun s => Y.curvature s^2/d) volume 0 p :=
    ((Y.curvature_continuous.pow 2).intervalIntegrable _ _).div_const _
  have c₆ : IntervalIntegrable (fun s => d*Y.force s^2) volume 0 p :=
    ((Y.force_continuous.pow 2).intervalIntegrable _ _).const_mul _
  have b := intervalIntegral.integral_mono_on Y.period_pos.le
    ((rate_cont Y L w).intervalIntegrable _ _)
    (((c₁.add c₂).add ((c₃.add c₄).const_mul (4*L^2))).add (c₅.add c₆))
    (fun s _ => force_young n h (Y.curvature s) (Y.curvature₁ s) (Y.force s) (u s)
      ‖Y.stress s‖ (stress_components Y s).1 (stress_components Y s).2)
  rw [intervalIntegral.integral_add ((c₁.add c₂).add ((c₃.add c₄).const_mul (4*L^2))) (c₅.add c₆),
    intervalIntegral.integral_add (c₁.add c₂) ((c₃.add c₄).const_mul (4*L^2)),
    intervalIntegral.integral_add c₁ c₂,intervalIntegral.integral_add c₅ c₆,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add c₃ c₄,intervalIntegral.integral_const,
    intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_neg,
    smul_eq_mul,mul_one,sub_zero] at b
  apply b.trans_eq
  unfold ClosedFrenetCurve.energy ClosedFrenetCurve.dissipation p
  ring

theorem Control.rate (c : Control Y q L u) (n : 0≤L) (r : 1≤q) (h : 0<d) :
    (∫ s in 0..Y.period,intrinsicRate Y L u s)≤
      4*L^2*((∫ s in 0..Y.period,mismatch Y L u s)+Y.period)+
      400000*q*(Y.energy/d+Y.period/d^2+d*Y.dissipation) := by
  have m : 0≤(∫ s in 0..Y.period,loss u Y.force s) :=
    intervalIntegral.integral_nonneg Y.period_pos.le (fun s _ => loss_pos _ _ _)
  have s : (∫ s in 0..Y.period,‖Y.stress s‖)/d ≤
      3*(Y.energy/d)+2*(Y.period/d^2+d*Y.dissipation) := by
    apply (div_le_div_of_nonneg_right (stress_scale Y h) h.le).trans_eq
    field_simp
  have p := Y.period_pos
  have v := Y.energy_pos
  have w := Y.dissipation_nonneg
  have a : 0≤q := by linarith
  have t₁ := mul_le_mul_of_nonneg_right r (show 0≤Y.energy/d by positivity)
  have t₂ := mul_le_mul_of_nonneg_right r (show 0≤d*Y.dissipation by positivity)
  have b := c.preliminary n h
  rw [show 2*Y.energy/d=2*(Y.energy/d) by ring] at b
  linarith only [b,c.integral n r h,m,mul_le_mul_of_nonneg_left s a,
    t₁,t₂,show 0≤q*(Y.energy/d) by positivity,show 0≤q*(Y.period/d^2) by positivity,
    show 0≤q*(d*Y.dissipation) by positivity]

end Variation

end

/-! ## A differentiable upper support at each positive time -/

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

def Upper (f : ℝ → ℝ) (t A : ℝ) :=
  ∃ (v : ℝ → ℝ) (b : ℝ), v t=f t ∧ (∀ s,0≤s → f s≤v s) ∧ HasDerivAt v b t ∧ b≤A

theorem first_rate (hf : X.IsNormalFEF) (m : unitTest l)
    (o : 0<L) (r : 1≤q) (h : 0<d) (i : 0<t) :
    Upper (along X l q L) t
      (4*L^2*(along X l q L t+X.length t)+
       400000*q*(X.energy t/d+X.length t/d^2+d*X.dissipation t)) := by
  let P := X.regularPositionAt i.le
  let u := profile P l q L
  let z := gap P.position l u
  have j : Winner P l q L u := winner P l q o
  obtain ⟨k,v⟩ := Fit.lip j
  refine ⟨support X l q L u,_,rfl,fun _ y => along_le X l q o v (Fit.per j) y,
    support_derivative hf l q L i v.continuous,?_⟩
  apply (j.spatial o m).trans
  have g := (j.control o m).rate o.le r h
  rw [P.closedFrenetCurve_period,P.closedFrenetCurve_energy,
    P.closedFrenetCurve_dissipation] at g
  apply g.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  unfold mismatch
  rw [j.penalty_eq]
  exact (below (setup P l q o) u).2.1

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.stress_scale
#print axioms LengthGrowth.LongChords.Variation.Control.rate
#print axioms LengthGrowth.LongChords.Variation.first_rate
