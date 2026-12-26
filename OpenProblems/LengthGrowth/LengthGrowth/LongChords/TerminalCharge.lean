import LengthGrowth.LongChords.ChargeComparison

/-! # A direct bound on the terminal weighted scalar variation -/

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

def barrier (T R q A s : ℝ) :=
  exp (4*s/T)*(6*q^2*A+100000000*q*R*fourthRoot s)

theorem barrier_cont (T R q A : ℝ) : Continuous (barrier T R q A) := by
  have := fourthRoot_continuous
  unfold barrier
  fun_prop

theorem barrier_deriv (T R q A : ℝ) (i : 0<s) :
    HasDerivAt (barrier T R q A)
      (4/T*barrier T R q A s+exp (4*s/T)*(25000000*q*(R/fourthRoot s^3))) s := by
  apply (((((hasDerivAt_id' s).const_mul 4).div_const T).exp).fun_mul
    (((fourthRoot_hasDerivAt i).const_mul (100000000*q*R)).const_add (6*q^2*A))).congr_deriv
  unfold barrier
  ring

theorem barrier_lower (h : 0<T) (w : 0≤s) (n : 0≤R) (j : 0≤q) {A : ℝ} (p : 0≤A) :
    6*q^2*A+100000000*q*R*fourthRoot s≤barrier T R q A s := by
  have := fourthRoot_nonneg s
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity))

theorem upperRecord.short (b : upperRecord X T R) (hf : X.IsNormalFEF)
    (m : unitTest l) (r : 1≤q) (h : 0<s) (ht : s≤T) (o : 0<L)
    (e : adjusted X l q L s=barrier T R q (X.length 0) s) :
    X.length s≤5*R*fourthRoot s := by
  have rp := b.pos (h.trans_le ht)
  have v := fourthRoot_pos h
  have w : 0<q := by linarith
  have p := X.length_pos (t:=0) le_rfl
  have i := b.length hf h.le ht
  have j : along X l q L s≤q^2*X.length s := score_top (X.regularPositionAt h.le) m q o
  have g : √s*X.energy s≤R*fourthRoot s := by
    rw [←fourthRoot_sq s]
    linarith only [mul_le_mul_of_nonneg_right (b s h ht) v.le]
  have k := barrier_lower (h.trans_le ht) h.le rp.le w.le p.le
  rw [←e,adjusted] at k
  by_contra! y
  have d : X.length s<5*X.length 0 := by linarith only [i,y]
  linarith only [j,k,mul_le_mul_of_nonneg_left d.le (sq_nonneg q),
    mul_le_mul_of_nonneg_left g w.le,show 0<q^2*X.length 0 by positivity,
    show 0≤q*R*fourthRoot s by positivity]

end Variation

end

/-! ## Strict contact inequality at the terminal regularization -/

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

theorem upperRecord.strict (b : upperRecord X T R) (hf : X.IsNormalFEF)
    (m : unitTest l) (r : 1≤q) (h : 0<s) (ht : s≤T)
    (e : adjusted X l q (1/√T) s=barrier T R q (X.length 0) s) :
    4*(1/√T)^2*(adjusted X l q (1/√T) s+X.length s)+
      q*(600000*(X.energy s/√s)+400000*(X.length s/s))<
      4/T*barrier T R q (X.length 0) s+exp (4*s/T)*(25000000*q*(R/fourthRoot s^3)) := by
  have i := h.trans_le ht
  have k := b.pos i
  have w : 0<q := by linarith
  have a := fourthRoot_pos h
  have j : X.length s/s≤5*(R/fourthRoot s^3) := by
    apply (div_le_div_of_nonneg_right (b.short hf m r h ht (by positivity) e) h.le).trans_eq
    conv_lhs => arg 2;rw [←fourthRoot_pow_four h.le]
    field_simp
  have d := (div_le_div_of_nonneg_left (X.length_nonneg s) h ht).trans j
  have z := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr
    (show 0≤4*s/T by positivity)) (show 0≤25000000*q*(R/fourthRoot s^3) by positivity)
  have v := mul_le_mul_of_nonneg_right r (show 0≤R/fourthRoot s^3 by positivity)
  rw [e,div_pow,one_pow,Real.sq_sqrt i.le,
    show ∀ x,4*(1/T)*(x+X.length s)=4/T*x+4*(X.length s/T) from fun x => by ring]
  linarith only [d,mul_le_mul_of_nonneg_left (b.scaled h ht) w.le,
    mul_le_mul_of_nonneg_left j w.le,z,v,show 0<R/fourthRoot s^3 by positivity]

theorem upperRecord.terminal (b : upperRecord X T R) (hf : X.IsNormalFEF)
    (m : unitTest l) (r : 1≤q) (h : 0<T) :
    along X l q (1/√T) T≤exp 4*(6*q^2*X.length 0+100000000*q*R*fourthRoot T) := by
  have o : 0<1/√T := by positivity
  have p := X.length_pos (t:=0) le_rfl
  have w : 0<q := by linarith
  have j : adjusted X l q (1/√T) 0<barrier T R q (X.length 0) 0 := by
    have a : along X l q (1/√T) 0≤q^2*X.length 0 := score_top (X.regularPositionAt le_rfl) m q o
    have n : fourthRoot 0=0 := by simp [fourthRoot]
    simp only [adjusted,barrier,Real.sqrt_zero,zero_mul,mul_zero,add_zero,n,zero_div,Real.exp_zero,
      one_mul]
    linarith only [a,show 0<q^2*X.length 0 by positivity]
  have g := contact_bound (adjusted_cont X l q o) (barrier_cont T R q (X.length 0)).continuousOn
    h j (fun s i z e => ⟨_,_,adjusted_rate hf m o r i,barrier_deriv T R q (X.length 0) i,
      b.strict hf m r i z.le e⟩)
  rw [barrier,show 4*T/T=4 by field_simp] at g
  apply le_trans _ g
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (X.energy_nonneg _)))

end Variation

end

/-! ## The finite running maximum of scaled energy -/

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

def recordEnergy (X : ForwardImmersion) (T : ℝ) :=
  sSup ((fun t => fourthRoot t*X.energy t) '' Icc 0 T)

theorem record_at (X : ForwardImmersion) (T : ℝ) :
    upperRecord X T (recordEnergy X T) := by
  have h : ContinuousOn (fun t => fourthRoot t*X.energy t) (Icc 0 T) :=
    (fourthRoot_continuous.continuousOn.mul X.energy_continuousOn).mono (fun _ y => y.1)
  intro t a b
  exact le_csSup (isCompact_Icc.bddAbove_image h) (mem_image_of_mem _ ⟨a.le,b⟩)

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.upperRecord.short
#print axioms LengthGrowth.LongChords.Variation.upperRecord.terminal
#print axioms LengthGrowth.LongChords.Variation.record_at
