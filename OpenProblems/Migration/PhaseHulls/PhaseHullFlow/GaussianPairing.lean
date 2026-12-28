import PhaseHullFlow.GaussianSums

/-! # Propagation of the periodized Gaussian pairing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def bellCap (P γ ν t : ℝ) := t^(-ν)*ceiling P (γ/t)
def sheet (P γ ν t c : ℝ) (n : ℕ) := fun x => images P (weight γ ν t) n (x-c)

theorem from_deriv (j : ∀ x,HasDerivAt f (g x) x) (l : Continuous g) :
    AbsolutelyContinuousOnInterval f 0 P := by
  have u : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun x => (j x).differentiableAt,l.congr fun x => (j x).deriv.symm⟩
  exact u.contDiffOn.absolutelyContinuousOnInterval

theorem sheets (P γ ν t c : ℝ) (n : ℕ) :
    Test P (sheet P γ ν t c n) (fun x => images P (first γ ν t) n (x-c))
      (fun x => images P (second γ ν t) n (x-c)) := by
  have a (x) : HasDerivAt (sheet P γ ν t c n) (images P (first γ ν t) n (x-c)) x := by
    have tmp := (ims_deriv (spatial γ ν t) P n _).comp x ((hasDerivAt_id' x).sub_const c)
    rw [mul_one] at tmp
    exact tmp
  have b (x) : HasDerivAt (fun y => images P (first γ ν t) n (y-c))
      (images P (second γ ν t) n (x-c)) x := by
    have tmp := (ims_deriv (spatial_twice γ ν t) P n _).comp x ((hasDerivAt_id' x).sub_const c)
    rw [mul_one] at tmp
    exact tmp
  have r : Continuous (fun x => images P (second γ ν t) n (x-c)) := by
    have j : Continuous (second γ ν t) := by unfold second weight;fun_prop
    exact (ims_ct j _ _).comp (continuous_id.sub continuous_const)
  exact ⟨from_deriv a (continuous_iff_continuousAt.mpr fun x => (b x).continuousAt),
    from_deriv b r,r.continuousOn,Eventually.of_forall fun x _ => (a x).deriv,
    Eventually.of_forall fun x _ => (b x).deriv,fun x _ =>
      (exp_pos _).le.trans (ims_zero (f:=weight γ ν t) (fun _ => (exp_pos _).le) P (x-c) n)⟩

theorem xy (i : x∈Icc 0 P) (j : c∈Icc 0 P) : |x-c|≤P := by
  rw [abs_le];constructor <;> linarith only [i.1,i.2,j.1,j.2]

theorem sheet_bound (p : 0<P) (i : x∈Icc 0 P) (j : c∈Icc 0 P)
    (l : 0<γ) (r : 0<t) (ν : ℝ) (n : ℕ) :
    sheet P γ ν t c n x ≤ bellCap P γ ν t := by
  rw [sheet,ims_linear (fun _ => factor (γ:=γ) (ν:=ν) r)]
  exact mul_le_mul_of_nonneg_left (ims_bound p (div_pos l r) (xy i j) n) (by positivity)
end Angular

end

/-! ## Monotone convergence of finite pairings -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def probe (P γ ν t c : ℝ) (f : ℝ → ℝ) :=
  ⨆ n,weighted P (sheet P γ ν t c n) f

theorem sheet_int (i : AC2 P f) (γ ν t c : ℝ) (n : ℕ) :
    IntervalIntegrable (fun x => sheet P γ ν t c n x*|deriv f x|) volume 0 P :=
  i.1.intervalIntegrable_deriv.abs.continuousOn_mul (sheets P γ ν t c n).weight.continuousOn

theorem increasing (p : 0<P) (i : AC2 P f) (γ ν t c : ℝ) :
    Monotone (fun n => weighted P (sheet P γ ν t c n) f) := by
  apply monotone_nat_of_le_succ
  intro n
  apply intervalIntegral.integral_mono_on p.le (sheet_int i _ _ _ _ n) (sheet_int i _ _ _ _ _)
  intro x _
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simp only [sheet,images]
  exact le_trans (le_add_of_nonneg_right (exp_pos _).le) (le_add_of_nonneg_right (exp_pos _).le)

theorem paired (p : 0<P) (i : AC2 P f) (j : c∈Icc 0 P) (l : 0<γ) (r : 0<t) (ν : ℝ) :
    Tendsto (fun n => weighted P (sheet P γ ν t c n) f) atTop (𝓝 (probe P γ ν t c f)) := by
  apply tendsto_atTop_ciSup (increasing p i _ _ _ _)
  refine ⟨bellCap P γ ν t*variation P f,?_⟩
  rintro _ ⟨n,rfl⟩
  change weighted P (sheet P γ ν t c n) f ≤ _
  rw [variation,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on p.le (sheet_int i _ _ _ _ n)
    (i.1.intervalIntegrable_deriv.abs.const_mul _)
  exact fun x k => mul_le_mul_of_nonneg_right (sheet_bound p k j l r ν n) (abs_nonneg _)
end Angular

end

/-! ## Euler inequality for the periodized weight -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem Rates.backward_images (r₀ : Rates α Λ γ ν) (u : a∈Icc α Λ) (p : 0<b)
    (y : b≤t) (e : 0<δ) (z : t+δ≤T) (P x : ℝ) (n : ℕ) :
    images P (weight γ ν t) n x + δ*(a*images P (second γ ν (t+δ)) n x) ≤
      images P (weight γ ν (t+δ)) n x+δ^2*ddCap ν b*images P (bell (γ/(2*T))) n x := by
  induction n with
  | zero => exact r₀.backward u p y e z x
  | succ n h =>
    simp only [images]
    linarith only [h,r₀.backward u p y e z (x-(n+1:ℝ)*P),
      r₀.backward u p y e z (x+(n+1:ℝ)*P)]

def errBound (P γ ν b T : ℝ) := ddCap ν b*ceiling P (γ/(2*T))

theorem Rates.estimate (r₀ : Rates α Λ γ ν) (u : a∈Icc α Λ) (p : 0<b)
    (y : b≤t) (e : 0<δ) (z : t+δ≤T) (p₀ : 0<P) (l : x∈Icc 0 P)
    (m : c∈Icc 0 P) (n : ℕ) :
    sheet P γ ν t c n x+δ*(a*images P (second γ ν (t+δ)) n (x-c)) ≤
      sheet P γ ν (t+δ) c n x+δ^2*errBound P γ ν b T := by
  have h : 0<T := by linarith
  apply (r₀.backward_images u p y e z P (x-c) n).trans
  rw [errBound,←mul_assoc (δ^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (ims_bound p₀ (div_pos r₀.pos (by positivity)) (xy l m) n) (by unfold ddCap;positivity))
end Angular

end

/-! ## Integration against the new angular density -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable (r₀ : Rates α Λ γ ν) (med : Medium P α Λ A) (j : Step P δ A f g q)
include r₀ med j

theorem update (p : 0<b) (y : b≤t) (z : t+δ≤T) (m : c∈Icc 0 P) (n : ℕ) :
    weighted P (sheet P γ ν t c n) g +
      δ*(∫ x in 0..P,images P (second γ ν (t+δ)) n (x-c)*|q x|) ≤
      weighted P (sheet P γ ν (t+δ) c n) g+δ^2*errBound P γ ν b T*variation P g := by
  have a := sheet_int j.new γ ν t c n
  have d := sheet_int j.new γ ν (t+δ) c n
  have u : IntervalIntegrable (fun x => images P (second γ ν (t+δ)) n (x-c)*|q x|) volume 0 P := ((sheets P γ ν (t+δ) c n).curvature.mul j.flux.continuousOn.abs).intervalIntegrable
    (μ:=volume)
  have v := j.new.1.intervalIntegrable_deriv.abs
  unfold weighted variation
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add a (u.const_mul _),←intervalIntegral.integral_add d (v.const_mul _)]
  apply intervalIntegral.integral_mono_ae_restrict med.per.le (a.add (u.const_mul _))
    (d.add (v.const_mul _))
  rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae j.law,ae_restrict_mem measurableSet_Ioc] with x h k
  have i := Ioc_subset_Icc_self k
  have l := med.band x i
  have s := med.pos.trans_le l.1
  have w : |q x|=A x*|deriv g x| := by
    rw [h (by rwa [uIoc_of_le med.per.le]),abs_div,abs_of_pos s,mul_div_cancel₀ _ s.ne']
  rw [w]
  linarith only [mul_le_mul_of_nonneg_right (r₀.estimate l p y j.time z med.per i m n)
    (abs_nonneg (deriv g x))]
end Angular

end

/-! ## Cancellation of the curvature term and passage to the limit -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem propagation (r₀ : Rates α Λ γ ν) (med : Medium P α Λ A) (j : Step P δ A f g q)
    (p : 0<b) (y : b≤t) (z : t+δ≤T) (m : c∈Icc 0 P) :
    probe P γ ν t c g ≤ probe P γ ν (t+δ) c f + δ^2*errBound P γ ν b T*variation P g := by
  have v := p.trans_le y
  have l := add_pos v j.time
  obtain ⟨a,d⟩ := seams med.per r₀.pos l ν c
  have k := paired med.per j.old m r₀.pos l ν
  have u := (k.add (a.abs.mul_const |g 0-f 0|)).add ((d.abs.const_mul δ).mul_const |q 0|)
  have e := u.add_const (δ^2*errBound P γ ν b T*variation P g)
  simp only [abs_zero,zero_mul,mul_zero,add_zero] at e
  apply le_of_tendsto_of_tendsto (paired med.per j.new m r₀.pos v ν) e
  apply Eventually.of_forall
  intro n
  have h := decay_test med j (sheets P γ ν (t+δ) c n)
  have w := update r₀ med j p y z m n
  unfold sheet at *
  linarith only [h,w]
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.sheets
#print axioms MigrationGeometry.PhaseHulls.Angular.sheet_bound
#print axioms MigrationGeometry.PhaseHulls.Angular.paired
#print axioms MigrationGeometry.PhaseHulls.Angular.Rates.estimate
#print axioms MigrationGeometry.PhaseHulls.Angular.update
#print axioms MigrationGeometry.PhaseHulls.Angular.propagation
