import PhaseHullFlow.AngularStep

/-! # Local angular variation including boundary errors -/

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

theorem ac_smooth (a : AbsolutelyContinuousOnInterval f 0 P) (h : ContDiff ℝ 1 g) :
    AbsolutelyContinuousOnInterval (fun x => g (f x)) 0 P := by
  obtain ⟨B,k⟩ := isCompact_uIcc.exists_bound_of_continuousOn a.continuousOn
  have l (x) (i : x∈uIcc 0 P) : f x∈Icc (-B) B := by
    have j := k x i
    rwa [Real.norm_eq_abs,abs_le] at j
  obtain ⟨K,r⟩ := (h.contDiffOn (s:=Icc (-B) B)).exists_lipschitzOnWith (by decide)
    (convex_Icc _ _) isCompact_Icc
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε e
  have y : 0<(K:ℝ)+1 := by positivity
  obtain ⟨δ,u,v⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp a _ (div_pos e y)
  refine ⟨δ,u,fun E j p => ?_⟩
  have t := (lt_div_iff₀ y).mp (v E j p)
  apply lt_of_le_of_lt _ t
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n s
  obtain ⟨x,z⟩ := j.1 n s
  exact (r.dist_le_mul _ (l _ x) _ (l _ z)).trans
    (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg)

def soft (ε x : ℝ) := √(x^2+ε^2)
def sign (ε x : ℝ) := x/soft ε x

theorem soft_pos (e : 0<ε) (x : ℝ) : 0<soft ε x := by unfold soft;positivity

theorem soft_cd (e : 0<ε) : ContDiff ℝ 1 (soft ε) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => by change x^2+ε^2≠0;positivity)

theorem sign_cd (e : 0<ε) : ContDiff ℝ 1 (sign ε) :=
  contDiff_id.div (soft_cd e) (fun x => (soft_pos e x).ne')

theorem soft_der (e : 0<ε) (x : ℝ) : HasDerivAt (soft ε) (sign ε x) x := by
  apply ((((hasDerivAt_id' x).fun_pow 2).add_const (ε^2)).sqrt (by positivity)).congr_deriv
  unfold sign soft
  ring

theorem sign_der (e : 0<ε) (x : ℝ) :
    HasDerivAt (sign ε) (ε^2/(soft ε x)^3) x := by
  have m := soft_pos e x
  apply ((hasDerivAt_id' x).div (soft_der e x) m.ne').congr_deriv
  have k : (soft ε x)^2=x^2+ε^2 := Real.sq_sqrt (by positivity)
  unfold sign
  field_simp
  linarith only [k]
end Angular

end

/-! ## Pointwise estimates and a test with a possibly unmatched seam -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem soft_bounds (e : 0<ε) (x : ℝ) : |x|≤soft ε x ∧ soft ε x≤|x|+ε ∧ ε≤soft ε x := by
  have m := soft_pos e x
  have k : (soft ε x)^2=x^2+ε^2 := Real.sq_sqrt (by positivity)
  refine ⟨le_of_sq_le_sq ?_ m.le,le_of_sq_le_sq ?_ (by positivity),le_of_sq_le_sq ?_ m.le⟩
  all_goals nlinarith only [k,sq_abs x,sq_nonneg x,sq_nonneg ε,mul_nonneg (abs_nonneg x) e.le]

theorem sign_bound (e : 0<ε) (x : ℝ) : |sign ε x|≤1 := by
  rw [sign,abs_div,abs_of_pos (soft_pos e x),div_le_one (soft_pos e x)]
  exact (soft_bounds e x).1

theorem sign_loss (e : 0<ε) (x : ℝ) : |x|≤sign ε x*x+ε := by
  have m := soft_pos e x
  have k : (soft ε x)^2=x^2+ε^2 := Real.sq_sqrt (by positivity)
  refine (soft_bounds e x).1.trans ?_
  unfold sign
  field_simp
  linarith only [k,mul_le_mul_of_nonneg_left (soft_bounds e x).2.2 e.le]

theorem test_le (e : 0<ε) (b : 0<α) (m : α≤a) (r : 0≤w) (y : ℝ) :
    w*|x/a| ≤ w*|y|+(ε/α)*w+(w*sign ε x)*(x/a-y) := by
  have p := b.trans_le m
  have i : sign ε x*y≤|y| := (le_abs_self _).trans (by
    rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound e _))
  rw [abs_div,abs_of_pos p]
  have u := (div_le_div_of_nonneg_right (sign_loss e x) p.le)
  rw [add_div] at u
  have z := u.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_left e.le b m))
  rw [mul_div_assoc] at z
  linarith only [mul_le_mul_of_nonneg_left z r,mul_le_mul_of_nonneg_left i r]

structure Test (P : ℝ) (B F J : ℝ → ℝ) : Prop where
  weight : AbsolutelyContinuousOnInterval B 0 P
  slope : AbsolutelyContinuousOnInterval F 0 P
  curvature : ContinuousOn J (uIcc 0 P)
  first : ∀ᵐ x,x∈uIoc 0 P → deriv B x=F x
  second : ∀ᵐ x,x∈uIoc 0 P → deriv F x=J x
  pos : ∀ x∈Icc 0 P,0≤B x

def weighted (P : ℝ) (B f : ℝ → ℝ) := ∫ x in 0..P,B x*|deriv f x|
end Angular

end

/-! ## Testing the change of angle with the regularized sign -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable (med : Medium P α Λ A) (j : Step P δ A f g q) (test : Test P B F J)

include med j test

theorem soft_test (e : 0<ε) :
    weighted P B g ≤ weighted P B f+(ε/α)*(∫ x in 0..P,B x)+
      ∫ x in 0..P,(B x*sign ε (q x))*deriv (fun y => g y-f y) x := by
  let H := fun x => B x*sign ε (q x)
  have s : AbsolutelyContinuousOnInterval H 0 P :=
    test.weight.fun_mul (ac_smooth j.flux (sign_cd e))
  have p := test.weight.continuousOn
  have k := (j.new.1.fun_sub j.old.1).intervalIntegrable_deriv.continuousOn_mul s.continuousOn
  have q₁ := j.old.1.intervalIntegrable_deriv.abs.continuousOn_mul p
  have q₂ := (p.intervalIntegrable (μ:=volume)).const_mul (ε/α)
  have w := (q₁.add q₂).add k
  unfold weighted
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add q₁ q₂,
    ←intervalIntegral.integral_add (q₁.add q₂) k]
  apply intervalIntegral.integral_mono_ae_restrict med.per.le
    (j.new.1.intervalIntegrable_deriv.abs.continuousOn_mul p) w
  rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae j.law,ae_restrict_of_ae j.old.1.ae_differentiableAt,
    ae_restrict_of_ae j.new.1.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc] with x h m n i
  have r : x∈uIoc 0 P := by rwa [uIoc_of_le med.per.le]
  have u := uIoc_subset_uIcc r
  have z := Ioc_subset_Icc_self i
  rw [((n u).hasDerivAt.fun_sub (m u).hasDerivAt).deriv,h r]
  exact test_le e med.pos (med.band _ z).1 (test.pos _ z) _
end Angular

end

/-! ## The sign derivative gives a nonpositive contribution -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable (med : Medium P α Λ A) (j : Step P δ A f g q) (test : Test P B F J)

include j test

theorem flux_test (p : 0<P) (e : 0<ε) :
    (∫ x in 0..P,(B x*sign ε (q x))*deriv (fun y => g y-f y) x) ≤
      |B P-B 0| *|g 0-f 0| - δ*(∫ x in 0..P,F x*deriv (fun y => soft ε (q y)) x) := by
  let H := fun x => B x*sign ε (q x)
  let m := fun x => g x-f x
  have i : AbsolutelyContinuousOnInterval H 0 P :=
    test.weight.fun_mul (ac_smooth j.flux (sign_cd e))
  have u : AbsolutelyContinuousOnInterval m 0 P := j.new.1.fun_sub j.old.1
  have y := (ac_smooth j.flux (soft_cd e)).intervalIntegrable_deriv.continuousOn_mul
    test.slope.continuousOn
  have z : δ*(∫ x in 0..P,F x*deriv (fun y => soft ε (q y)) x) ≤
      ∫ x in 0..P,deriv H x*m x := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_ae_restrict p.le (y.const_mul _)
      (i.intervalIntegrable_deriv.mul_continuousOn u.continuousOn)
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae j.flux.ae_differentiableAt,ae_restrict_of_ae test.first,
      ae_restrict_of_ae test.weight.ae_differentiableAt,ae_restrict_of_ae j.flow,
      ae_restrict_mem measurableSet_Ioc] with x a b c d r
    have l : x∈uIoc 0 P := by rwa [uIoc_of_le p.le]
    have h := uIoc_subset_uIcc l
    have v := (a h).hasDerivAt
    have f₁ := (c h).hasDerivAt.fun_mul ((sign_der e _).comp x v)
    have f₂ := (soft_der e _).comp x v
    unfold Function.comp at f₁ f₂
    unfold H m
    rw [f₁.deriv,f₂.deriv,b l,←d l]
    have n := test.pos x (Ioc_subset_Icc_self r)
    have t := soft_pos e (q x)
    have w := j.time
    linarith only [show 0≤B x*(ε^2/soft ε (q x)^3)*δ*(deriv q x)^2 by positivity]
  have k : H P*m P-H 0*m 0≤|B P-B 0| *|g 0-f 0| := by
    have v : m P=m 0 := by unfold m;linarith only [j.seam]
    rw [v,←sub_mul]
    unfold H m
    rw [j.loop,←sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (sign_bound e _)) (abs_nonneg _)
  change (∫ x in 0..P,H x*deriv m x) ≤ _
  rw [i.integral_mul_deriv_eq_deriv_mul u]
  exact sub_le_sub k z
end Angular

end

/-! ## Control of boundary terms for one test -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable (med : Medium P α Λ A) (j : Step P δ A f g q) (test : Test P B F J)

include j test

theorem second_test (p : 0<P) (e : 0<ε) :
    -(∫ x in 0..P,F x*deriv (fun y => soft ε (q y)) x) ≤
      (∫ x in 0..P,J x*|q x|)+ε*(∫ x in 0..P,|J x|)+|F P-F 0| *(|q 0|+ε) := by
  have s := ac_smooth j.flux (soft_cd e)
  have a : ContinuousOn (fun x => J x*|q x|) (uIcc 0 P) := test.curvature.mul j.flux.continuousOn.abs
  have b := test.curvature.abs.intervalIntegrable (μ:=volume)
  have r : (∫ x in 0..P,deriv F x*soft ε (q x)) ≤
      (∫ x in 0..P,J x*|q x|)+ε*(∫ x in 0..P,|J x|) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
      a.intervalIntegrable (b.const_mul _)]
    apply intervalIntegral.integral_mono_ae_restrict p.le
      (test.slope.intervalIntegrable_deriv.mul_continuousOn s.continuousOn)
      (a.intervalIntegrable.add (b.const_mul _))
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae test.second,ae_restrict_mem measurableSet_Ioc] with x k i
    rw [k (by rwa [uIoc_of_le p.le])]
    obtain ⟨u,v,_⟩ := soft_bounds e (q x)
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (J x)) (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr v) (abs_nonneg (J x))]
  have h : (F 0-F P)*soft ε (q 0)≤|F P-F 0| *(|q 0|+ε) := by
    rw [abs_sub_comm]
    exact mul_le_mul (le_abs_self _) (soft_bounds e _).2.1 (soft_pos e _).le (abs_nonneg _)
  rw [test.slope.integral_mul_deriv_eq_deriv_mul s,j.loop]
  linarith only [h,r]
end Angular

end

/-! ## A weighted variation inequality for one time step -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem closed_at_zero (h : ∀ ε>0,x≤y+ε*k) : x≤y := by
  have u := ge_of_tendsto ((tendsto_inv_atTop_zero.mul_const k).const_add y)
    ((eventually_gt_atTop (0:ℝ)).mono fun ε j => h _ (inv_pos.mpr j))
  simpa only [zero_mul,add_zero] using u

variable (med : Medium P α Λ A) (j : Step P δ A f g q) (test : Test P B F J)

include med j

theorem decay_test (test : Test P B F J) :
    weighted P B g ≤ weighted P B f + δ*(∫ x in 0..P,J x*|q x|) +
      |B P-B 0| *|g 0-f 0| + δ*|F P-F 0| *|q 0| := by
  apply closed_at_zero (k:=(1/α)*(∫ x in 0..P,B x)+δ*((∫ x in 0..P,|J x|)+|F P-F 0|))
  intro ε e
  have h := mul_le_mul_of_nonneg_left (second_test j test med.per e) j.time.le
  have u := soft_test med j test e
  rw [show ε/α=ε*(1/α) by ring] at u
  linarith only [u,h,flux_test j test med.per e]

theorem decreasing : variation P g ≤ variation P f := by
  have h : Test P (fun _ => 1) (fun _ => 0) (fun _ => 0) :=
    ⟨ac_const _ _ _,ac_const _ _ _,continuousOn_const,
      Eventually.of_forall (fun x _ => (hasDerivAt_const x _).deriv),
      Eventually.of_forall (fun x _ => (hasDerivAt_const x _).deriv),fun _ _ => zero_le_one⟩
  simpa [weighted,variation] using decay_test med j h
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.ac_smooth
#print axioms MigrationGeometry.PhaseHulls.Angular.soft_der
#print axioms MigrationGeometry.PhaseHulls.Angular.sign_der
#print axioms MigrationGeometry.PhaseHulls.Angular.sign_bound
#print axioms MigrationGeometry.PhaseHulls.Angular.sign_loss
#print axioms MigrationGeometry.PhaseHulls.Angular.test_le
#print axioms MigrationGeometry.PhaseHulls.Angular.soft_test
#print axioms MigrationGeometry.PhaseHulls.Angular.flux_test
#print axioms MigrationGeometry.PhaseHulls.Angular.second_test
#print axioms MigrationGeometry.PhaseHulls.Angular.decay_test
#print axioms MigrationGeometry.PhaseHulls.Angular.decreasing
