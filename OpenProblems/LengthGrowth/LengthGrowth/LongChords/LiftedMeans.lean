import LengthGrowth.LongChords.TerminalCharge

/-! # Material variation controls both ends of the intrinsic chord -/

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

theorem increment_total (cf : Continuous f) (j : ∀ s,f (s+p)=f s+K) (d : ℝ) :
    (∫ s in 0..p,f (s+d)-f s)=d*K := by
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
    (cf.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,zero_add,add_comm p d]
  have m := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cf.intervalIntegrable 0 p) (cf.intervalIntegrable p (d+p))
  have n := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cf.intervalIntegrable 0 d) (cf.intervalIntegrable d (d+p))
  have q : (∫ x in p..d+p,f x)=(∫ x in 0..d,f x)+d*K := by
    have g := intervalIntegral.integral_comp_add_right (a:=0) (b:=d) f p
    rw [zero_add] at g
    rw [←g]
    simp_rw [j]
    rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  linarith only [m,n,q]

theorem pulled_mean (P : PeriodicRegularPosition) (v : 0<d)
    (e : LipschitzWith k u) (z : Function.Periodic u P.period) :
    mean P.length d (pulled P u)≤tv P.period u := by
  let B (x : ℝ) := ∫ t in 0..P.arclengthInverse x,|deriv u t|
  have c : Continuous B := (intervalIntegral.continuous_primitive (finite e) 0).comp P.inverse_continuous
  have w (x) : B (x+P.length)=B x+tv P.period u := by
    unfold B
    rw [P.inverse_add_length,←intervalIntegral.integral_add_adjacent_intervals (finite e _ _)
      (finite e (P.arclengthInverse x) _),tv_lap z]
  have cp : Continuous (pulled P u) := e.continuous.comp P.inverse_continuous
  unfold mean diff
  rw [intervalIntegral.integral_div,div_le_iff₀ v,mul_comm,←increment_total c w d]
  apply intervalIntegral.integral_mono_on P.length_pos.le
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop)
  intro s _
  have m : P.arclengthInverse s≤P.arclengthInverse (s+d) :=
    P.arclength_strictMono.le_iff_le.mp (by
      rw [P.arclength_inverse_left,P.arclength_inverse_left]
      exact le_add_of_nonneg_right v.le)
  unfold B
  rw [intervalIntegral.integral_interval_sub_left (finite e 0 _) (finite e 0 _)]
  exact endpoint e m

theorem by_discrepancy (n : 0≤p) (v : 0<d) (cf : Continuous f) (cu : Continuous u)
    (cz : Continuous w) (pw : Function.Periodic w p) (e : ∀ x,u x-f x=w x) :
    mean p d f≤mean p d u+2*(∫ x in 0..p,|w x|)/d := by
  have s : Continuous (fun x => |w (x+d)|) := by fun_prop
  have c : Continuous (fun x => |u (x+d)-u x|) := by fun_prop
  have b : (∫ x in 0..p,|f (x+d)-f x|)≤
      ∫ x in 0..p,|u (x+d)-u x| + |w (x+d)| + |w x| := by
    apply intervalIntegral.integral_mono_on n (by apply Continuous.intervalIntegrable;fun_prop)
      (((c.add s).add cz.abs).intervalIntegrable _ _)
    intro x _
    change _≤|u (x+d)-u x| + |w (x+d)| + |w x|
    rw [←e,←e,abs_sub_comm (u (x+d)) (f (x+d))]
    linarith only [abs_sub_le (f (x+d)) (u (x+d)) (f x),abs_sub_le (u (x+d)) (u x) (f x)]
  have i := c.intervalIntegrable 0 p (μ:=volume)
  have j := s.intervalIntegrable 0 p (μ:=volume)
  have h : Function.Periodic (fun x => |w x|) p := fun x => congrArg abs (pw x)
  rw [intervalIntegral.integral_add (i.add j) (cz.abs.intervalIntegrable _ _),
    intervalIntegral.integral_add i j,
    intervalIntegral.integral_comp_add_right (fun x => |w x|),zero_add,add_comm p,
    h.intervalIntegral_add_eq d 0,zero_add] at b
  unfold mean diff
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,←add_div]
  apply div_le_div_of_nonneg_right _ v.le
  linarith only [b]

end Variation

end

/-! ## Weighted discrepancy pays for both chord endpoints -/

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

theorem pay (e : 0<q) (v : 0<d) (a : L*d^2=q^3) (z k : ℝ) :
    q^2*2/d* |z|≤(k^2/2+L)*z^2+q := by
  have b : 2*q^2* |z| *d≤q^3*z^2+q*d^2 := by
    linarith only [mul_nonneg e.le (sq_nonneg (q* |z| -d)),
      show q*(q* |z|)^2=q^3*z^2 by rw [mul_pow,sq_abs];ring]
  rw [←a] at b
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos v)
  rw [show q^2*2/d* |z| *d^2=2*q^2* |z| *d by field_simp]
  linarith only [b,show 0≤k^2*z^2*d^2 by positivity]

theorem Winner.mean_cost (i : Winner P l q L u) (e : 0<q)
    (v : 0<d) (a : L*d^2=q^3) :
    q^2*mean P.length d (projection l P.closedFrenetCurve.curve)≤
      cost P.period (q^2) (weight L P.position) (projection l P.position) u+q*P.length := by
  let f := projection l P.closedFrenetCurve.curve
  let z := pulled P (gap P.position l u)
  have cf : Continuous f := l.continuous.comp P.unitSpeedPosition_smooth.continuous
  have cz : Continuous z := i.cg.comp P.inverse_continuous
  obtain ⟨k,b⟩ := Fit.lip i
  have cu : Continuous (pulled P u) := b.continuous.comp P.inverse_continuous
  have m := by_discrepancy P.length_pos.le v cf cu cz (pulled_per P i.pg) (fun _ => rfl)
  have n := pulled_mean P v b (Fit.per i)
  have g : (∫ x in 0..P.length,q^2*2/d* |z x|) ≤
      ∫ x in 0..P.length,mismatch P.closedFrenetCurve L z x+q := by
    apply intervalIntegral.integral_mono_on P.length_pos.le
      ((cz.abs.const_mul _).intervalIntegrable _ _)
      (((mismatch_cont P.closedFrenetCurve L cz).add continuous_const).intervalIntegrable _ _)
    intro x _
    exact pay e v a _ _
  have w := mismatch_cont P.closedFrenetCurve L cz
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (w.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at g
  unfold mismatch z at g
  rw [i.penalty_eq] at g
  unfold cost
  have y := mul_le_mul_of_nonneg_left (m.trans (add_le_add_left n _)) (sq_nonneg q)
  apply y.trans
  rw [mul_add,add_assoc,show q^2*(2*(∫ x in 0..P.length,|z x|)/d)=
    q^2*2/d*(∫ x in 0..P.length,|z x|) by ring]
  exact add_le_add_right (g.trans_eq (by rw [mul_comm P.length q])) _

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.pulled_mean
#print axioms LengthGrowth.LongChords.Variation.by_discrepancy
#print axioms LengthGrowth.LongChords.Variation.Winner.mean_cost
