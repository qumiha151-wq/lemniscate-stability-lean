import PhaseHullFlow.ProjectionBounds

/-! # A nonzero projected tangent and the factored scalar velocity -/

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
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

theorem balance_point (p : 0<P) (i : ContinuousOn f (uIcc 0 P)) (j : (∫ s in 0..P,f s)=0) :
    ∃ x∈Icc 0 P,f x≤0 := by
  by_contra! r
  rw [uIcc_of_le p.le] at i
  exact (intervalIntegral.integral_pos p i (fun x h => (r _ (Ioc_subset_Icc_self h)).le)
    ⟨0,⟨le_rfl,p.le⟩,r _ ⟨le_rfl,p.le⟩⟩).ne' j

theorem along_zero (z : Slice P) (A B : ℝ) :
    ∃ s∈Icc 0 P,dot A B (z.x s) (z.y s)=0 := by
  let f := along A B (z.tangent z.x) (z.tangent z.y)
  have b := z.tangent_cont z.ax
  have c := z.tangent_cont z.ay
  have i : ContinuousOn f (uIcc 0 P) :=
    (continuousOn_const.mul b).add (continuousOn_const.mul c)
  have j : (∫ s in 0..P,f s)=0 := by
    unfold f along dot
    rw [intervalIntegral.integral_add (b.intervalIntegrable.const_mul _)
      (c.intervalIntegrable.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    unfold Slice.tangent
    rw [z.closeX,z.closeY];ring
  obtain ⟨x,u,v⟩ := balance_point z.period i j
  obtain ⟨y,w,e⟩ := balance_point z.period i.fun_neg (by rw [intervalIntegral.integral_neg,j,neg_zero])
  rw [uIcc_of_le z.period.le] at i
  obtain ⟨s,l,r⟩ := isPreconnected_Icc.intermediate_value u w i ⟨v,neg_nonpos.mp e⟩
  have a := z.positive s
  refine ⟨s,l,?_⟩
  unfold f along dot Slice.tangent at r
  field_simp at r
  simpa only [dot,mul_zero] using r

theorem axis_parallel (z : Slice P) (h : A^2+B^2=1) :
    ∃ s∈Icc 0 P,|dot A B (z.x s) (z.y s)|=1 := by
  obtain ⟨s,l,r⟩ := along_zero z (-B) A
  have y : dot A B (z.x s) (z.y s)^2 + dot (-B) A (z.x s) (z.y s)^2 =
      (A^2+B^2)*(z.x s^2+z.y s^2) := by unfold dot;ring
  rw [h,z.unit,r] at y
  refine ⟨s,l,?_⟩
  nlinarith only [y,sq_abs (dot A B (z.x s) (z.y s)),abs_nonneg (dot A B (z.x s) (z.y s))]

theorem slope_active (z : Slice P) (h : A^2+B^2=1) :
    ∃ s∈Icc 0 P,along A B (z.tangent z.x) (z.tangent z.y) s≠0 := by
  obtain ⟨s,l,r⟩ := axis_parallel z h
  refine ⟨s,l,fun e => ?_⟩
  have a := z.positive s
  unfold along dot Slice.tangent at e
  field_simp at e
  unfold dot at r
  rw [e,mul_zero,abs_zero] at r
  exact zero_ne_one r

end

/-! ## Factoring the actual weak velocity in a scalar projection -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

def speedX (β : ℝ) (Z : ℝ → Slice P) t := (Z t).velocity β (Z t).x
def speedY (β : ℝ) (Z : ℝ → Slice P) t := (Z t).velocity β (Z t).y

theorem component_factor (z : Slice P) (β : ℝ) (h : AC2 P f) :
    ∀ᵐ x,x∈uIoc 0 P → z.velocity β f x= -(3*β)*fieldW z x*
      (fieldW z x*deriv (z.tangent f) x+deriv (fieldW z) x*z.tangent f x) := by
  have r : (fun t => z.u t^2*f t)=(fun t => fieldW z t*z.tangent f t) := by
    ext t
    have u := z.positive t
    unfold fieldW Slice.tangent
    field_simp
  filter_upwards [h.1.ae_differentiableAt,z.au.1.ae_differentiableAt,
    (tangent_ac z h).ae_differentiableAt,(ac_pow z.au.1 4).ae_differentiableAt]
    with s a b c d y
  have k := uIoc_subset_uIcc y
  have w : DifferentiableAt ℝ (fieldW z) s := d k
  rw [z.velo_formula (a k) (b k),r,(w.hasDerivAt.fun_mul (c k).hasDerivAt).deriv]
  unfold fieldW
  ring

theorem projected_equation (z : Slice P) (A B β : ℝ) :
    ∀ᵐ x,x∈uIoc 0 P →
      along A B (z.velocity β z.x) (z.velocity β z.y) x =
      -(3*β)*fieldW z x*(fieldW z x*deriv (along A B (z.tangent z.x) (z.tangent z.y)) x+
        deriv (fieldW z) x*along A B (z.tangent z.x) (z.tangent z.y) x) := by
  filter_upwards [component_factor z β z.ax,component_factor z β z.ay,
    (tangent_ac z z.ax).ae_differentiableAt,(tangent_ac z z.ay).ae_differentiableAt]
    with s g h a b y
  have k := uIoc_subset_uIcc y
  rw [along_deriv _ _ (a k) (b k)]
  unfold along dot
  rw [g y,h y]
  ring

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.axis_parallel
#print axioms MigrationGeometry.PhaseHulls.slope_active
#print axioms MigrationGeometry.PhaseHulls.projected_equation
