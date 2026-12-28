import PhaseHullFlow.PeriodicFilters

/-! # An implicit angular step on a continuous medium -/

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

structure Medium (P α Λ : ℝ) (A : ℝ → ℝ) : Prop where
  per : 0<P
  pos : 0<α
  cont : ContinuousOn A (Icc 0 P)
  band : ∀ x∈Icc (0:ℝ) P,A x∈Icc α Λ

structure Step (P δ : ℝ) (A f g q : ℝ → ℝ) : Prop where
  time : 0<δ
  old : AC2 P f
  new : AC2 P g
  flux : AbsolutelyContinuousOnInterval q 0 P
  loop : q P=q 0
  seam : g P-g 0=f P-f 0
  flow : ∀ᵐ x,x∈uIoc 0 P → δ*deriv q x=g x-f x
  law : ∀ᵐ x,x∈uIoc 0 P → deriv g x=q x/A x

theorem Medium.ceil (a : Medium P α Λ A) : α≤Λ :=
  (a.band 0 ⟨le_rfl,a.per.le⟩).1.trans (a.band 0 ⟨le_rfl,a.per.le⟩).2

theorem Medium.nz (a : Medium P α Λ A) (i : x∈Icc 0 P) : 0<A x :=
  a.pos.trans_le (a.band x i).1

theorem Medium.filters (a : Medium P α Λ A) (i : AC2 P f) (j : c≠0) :
    ∃ q, Twice P c (fun x => α*deriv f x+(1-α/A x)*q x) q := by
  have g := a.pos.trans_le a.ceil
  refine flux_exists a.per j (i.1.intervalIntegrable_deriv.const_mul α)
    (continuousOn_const.sub (continuousOn_const.div a.cont (fun _ h => (a.nz h).ne')))
    (sub_nonneg.mpr ((div_le_one g).mpr a.ceil)) (sub_lt_self 1 (div_pos a.pos g)) ?_
  intro x u
  have e := (a.band x u)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (a.nz u)).mpr e.1))]
  exact sub_le_sub_left (div_le_div_of_nonneg_left a.pos.le (a.nz u) e.2) _

theorem derivative_sq (p : 0<P) (a : ContinuousOn q (Icc 0 P))
    (i : ∀ᵐ x,x∈uIoc 0 P → deriv g x=q x) :
    IntervalIntegrable (fun x => deriv g x^2) volume 0 P := by
  have k : ContinuousOn (fun x => q x^2) (uIcc 0 P) := by
    rw [uIcc_of_le p.le]
    exact a.pow 2
  apply k.intervalIntegrable.congr_ae
  filter_upwards [ae_restrict_of_ae i,ae_restrict_mem measurableSet_uIoc] with x z l
  rw [z l]
end Angular

end

/-! ## Existence of the periodic flux and preservation of the angle increment -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem Medium.solve (a : Medium P α Λ A) (h : 0<δ) (i : AC2 P f) :
    ∃ g q, Step P δ A f g q := by
  let c := 1/√(δ*α)
  have p := mul_pos h a.pos
  have j : 0<c := one_div_pos.mpr (Real.sqrt_pos.mpr p)
  have y : δ*c^2*α=1 := by
    unfold c
    rw [div_pow,Real.sq_sqrt p.le,one_pow]
    have z := a.pos
    field_simp
  obtain ⟨q,w,u,v⟩ := a.filters i j.ne'
  let g := fun x => f x+δ*c*(q x-w x)
  have z : AbsolutelyContinuousOnInterval g 0 P :=
    i.1.fun_add ((v.1.fun_sub u.1).const_mul _)
  have d : ∀ᵐ x,x∈uIoc 0 P → deriv g x=q x/A x := by
    filter_upwards [i.1.ae_differentiableAt,u.1.ae_differentiableAt,v.1.ae_differentiableAt,
      u.2.2,v.2.2] with x a₁ b₁ c₁ d₁ e₁ l
    have r := uIoc_subset_uIcc l
    have f₁ := (a₁ r).hasDerivAt.fun_add
      (((c₁ r).hasDerivAt.fun_sub (b₁ r).hasDerivAt).const_mul (δ*c))
    unfold g
    rw [f₁.deriv,e₁ l,d₁ l]
    linear_combination (q x/A x-deriv f x)*y
  refine ⟨g,q,h,i,⟨z,derivative_sq a.per ?_ d⟩,v.1,v.2.1,?_,?_,d⟩
  · have b := v.1.continuousOn
    rw [uIcc_of_le a.per.le] at b
    exact b.div a.cont (fun _ r => (a.nz r).ne')
  · unfold g
    rw [u.2.1,v.2.1]
    ring
  filter_upwards [v.2.2] with x l e
  rw [l e]
  unfold g
  ring
end Angular

end

/-! ## One-step control of the change of angle -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def dirichlet (P : ℝ) (A f : ℝ → ℝ) :=
  ∫ x in 0..P,A x*deriv f x^2

theorem two_parts (i : AbsolutelyContinuousOnInterval f 0 P)
    (j : AbsolutelyContinuousOnInterval g 0 P) (e : f P=f 0) (l : g P=g 0) :
    (∫ x in 0..P, f x*deriv g x) = -(∫ x in 0..P,deriv f x*g x) := by
  rw [i.integral_mul_deriv_eq_deriv_mul j,e,l,sub_self,zero_sub]

theorem Medium.uc (a : Medium P α Λ A) : ContinuousOn A (uIcc 0 P) := by
  rw [uIcc_of_le a.per.le];exact a.cont

theorem Medium.energy (a : Medium P α Λ A) (i : Step P δ A f g q) :
    dirichlet P A g + (2/δ)*gap P g f ≤ dirichlet P A f := by
  have j := i.new.1.fun_sub i.old.1
  have l := two_parts j i.flux (show g P-f P=g 0-f 0 by linarith only [i.seam]) i.loop
  have k := j.intervalIntegrable_deriv.mul_continuousOn i.flux.continuousOn
  have z : (1/δ)*gap P g f=∫ x in 0..P,(g x-f x)*deriv q x := by
    unfold gap normSq
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [i.flow] with x r t
    rw [←r t]
    have b := i.time
    field_simp
  have y : dirichlet P A g ≤ dirichlet P A f + 2*(∫ x in 0..P,
      deriv (fun t => g t-f t) x*q x) := by
    unfold dirichlet
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
      (i.old.weighted a.uc) (k.const_mul _)]
    apply intervalIntegral.integral_mono_ae_restrict a.per.le (i.new.weighted a.uc)
      ((i.old.weighted a.uc).add (k.const_mul _))
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae i.law,ae_restrict_of_ae i.old.1.ae_differentiableAt,
      ae_restrict_of_ae i.new.1.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc] with x t m n u
    have e : x∈uIoc 0 P := by rwa [uIoc_of_le a.per.le]
    have h := uIoc_subset_uIcc e
    have b := a.nz (Ioc_subset_Icc_self u)
    rw [((n h).hasDerivAt.fun_sub (m h).hasDerivAt).deriv,←(eq_div_iff b.ne').mp (t e)]
    linarith only [mul_nonneg b.le (sq_nonneg (deriv g x-deriv f x))]
  rw [show 2/δ=2*(1/δ) by ring,mul_assoc,z,l]
  linarith only [y]
end Angular

end

/-! ## Converting between weighted and unweighted angle energy -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def slopeCost (P : ℝ) (f : ℝ → ℝ) := normSq P (deriv f)
def variation (P : ℝ) (f : ℝ → ℝ) := ∫ x in 0..P,|deriv f x|

theorem Medium.compare (a : Medium P α Λ A) (i : AC2 P f) :
    α*slopeCost P f ≤ dirichlet P A f ∧ dirichlet P A f ≤ Λ*slopeCost P f := by
  unfold slopeCost normSq dirichlet
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on a.per.le (i.2.const_mul _) (i.weighted a.uc)
      (fun x r => mul_le_mul_of_nonneg_right (a.band _ r).1 (sq_nonneg _)),
    intervalIntegral.integral_mono_on a.per.le (i.weighted a.uc) (i.2.const_mul _)
      (fun x r => mul_le_mul_of_nonneg_right (a.band _ r).2 (sq_nonneg _))⟩

theorem Medium.nonnegative (a : Medium P α Λ A) (i : AC2 P f) :
    0≤dirichlet P A f :=
  (mul_nonneg a.pos.le (norm_nonneg a.per (deriv f))).trans (a.compare i).1

theorem variation_nonneg (p : 0<P) (f : ℝ → ℝ) : 0≤variation P f :=
  intervalIntegral.integral_nonneg p.le (fun _ _ => abs_nonneg _)

theorem Medium.flux_bound (a : Medium P α Λ A) (i : Step P δ A f g q) :
    (∫ x in 0..P,|q x|)≤Λ*variation P g := by
  rw [variation,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict a.per.le
    i.flux.continuousOn.abs.intervalIntegrable (i.new.1.intervalIntegrable_deriv.abs.const_mul _)
  rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae i.law,ae_restrict_mem measurableSet_Ioc] with x h j
  have b := Ioc_subset_Icc_self j
  have e := (eq_div_iff (a.nz b).ne').mp (h (by rwa [uIoc_of_le a.per.le]))
  rw [←e,abs_mul,abs_of_pos (a.nz b),mul_comm]
  exact mul_le_mul_of_nonneg_right (a.band x b).2 (abs_nonneg _)
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Medium.filters
#print axioms MigrationGeometry.PhaseHulls.Angular.derivative_sq
#print axioms MigrationGeometry.PhaseHulls.Angular.Medium.solve
#print axioms MigrationGeometry.PhaseHulls.Angular.Medium.energy
#print axioms MigrationGeometry.PhaseHulls.Angular.Medium.compare
#print axioms MigrationGeometry.PhaseHulls.Angular.Medium.flux_bound
