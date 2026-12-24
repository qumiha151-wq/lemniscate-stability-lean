import Migration.Carrier.OppositeHeat.SmoothAngle

/-! # Smooth division by a transverse factor with time as parameter -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TurnDivision

section
open Departure Departure.Segment Evolution
variable {S H : ℝ × ℝ → ℝ} {z y : ℝ × ℝ} {t x u r : ℝ}

/-- One derivative on the segment is enough for the factorization identity. -/
theorem radial_factor (h : ∀ s ∈ unit, ContDiffAt ℝ 1 S (s*y.1,y.2)) :
    S y - S (0,y.2) = y.1 * quotient S y := by
  have d (s : ℝ) (e : s∈unit) :
      HasDerivAt (fun v => S (v*y.1,y.2)) (y.1 • radial S (y,s)) s := by
    have a := ((hasDerivAt_id' s).mul_const y.1).prodMk (hasDerivAt_const s y.2)
    apply (((h s e).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s a).congr_deriv
    rw [radial,← map_smul]
    simp [Prod.smul_mk]
  have c : ContinuousOn (fun s => radial S (y,s)) unit := by
    intro s e
    have f := (h s e).fderiv_right (m:=0) (by simp)
    exact ((f.continuousAt.comp (f:=fun v => (v*y.1,y.2)) (x:=s)
      (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f:=fun s => S (s*y.1,y.2)) (f':=fun s => y.1 • radial S (y,s)) zero_le_one
    (fun s e => (d s e).continuousAt.continuousWithinAt)
    (fun s e => d s (Ioo_subset_Icc_self e))
    (ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le zero_le_one]; exact (continuousOn_const (c:=y.1)).smul c))
  rw [intervalIntegral.integral_smul,one_mul,zero_mul,Prod.mk.eta,smul_eq_mul] at j
  rw [quotient,unitAvg_interval,j]

theorem near_segments (h : ContDiffAt ℝ ∞ S (0,t)) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (0,t), ∀ s∈unit, ContDiffAt ℝ 1 S (s*y.1,y.2) := by
  obtain ⟨r,p,d⟩ := Metric.mem_nhds_iff.mp
    ((h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  filter_upwards [Metric.ball_mem_nhds (0,t) p] with y k s e
  apply d
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at k ⊢
  refine ⟨?_,k.2⟩
  rw [abs_mul,abs_of_nonneg e.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) e.2).trans_lt k.1

end

/-! ## Cancellation of one real coordinate when the quotient is only continuous -/

section
open Departure Departure.Segment Evolution
variable {S H : ℝ × ℝ → ℝ} {z y : ℝ × ℝ} {t x u r : ℝ}

theorem remove_axis (c : ∀ᶠ p in 𝓝 (0,t), ContinuousAt H p)
    (h : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 * H p) (0,t)) :
    ContDiffAt ℝ ∞ H (0,t) := by
  let F (p : ℝ × ℝ) := p.1 * H p
  have a : Good F (0,t) := by
    intro s _
    simpa only [mul_zero] using h
  have q := a.smooth
  have d : ∀ᶠ p in 𝓝 (0,t), p.1 ≠ 0 → H p = quotient F p := by
    filter_upwards [near_segments h] with p e n
    have b := radial_factor (S:=F) e
    apply mul_left_cancel₀ n
    simpa only [F,zero_mul,sub_zero] using b
  apply q.congr_of_eventuallyEq
  filter_upwards [c,d.eventually_nhds,
    (q.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with p u v w
  by_cases r : p.1=0
  · have z : Tendsto (fun s : ℝ => (s,p.2)) (𝓝[>] 0) (𝓝 p) := by
      rw [show p = (0,p.2) from Prod.ext r rfl]
      exact (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
    apply tendsto_nhds_unique_of_eventuallyEq (u.tendsto.comp z) (w.continuousAt.tendsto.comp z)
    filter_upwards [z.eventually v,self_mem_nhdsWithin] with s e k
    exact e (ne_of_gt k)
  exact v.self_of_nhds r

theorem divide_axis (p : ∀ᶠ w in 𝓝 y, ContinuousAt H w)
    (h : ContDiffAt ℝ ∞ (fun w => w.1 * H w) y) : ContDiffAt ℝ ∞ H y := by
  by_cases r : y.1=0
  · obtain ⟨s,t⟩ := y
    change s=0 at r
    subst s
    exact remove_axis p h
  apply (h.div contDiffAt_fst r).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_ne r] with z b
  exact (mul_div_cancel_left₀ _ b).symm

end

/-! ## A smooth transverse function is a local coordinate with time as parameter -/

section
open Departure Departure.Segment Evolution
variable {S H : ℝ × ℝ → ℝ} {z y : ℝ × ℝ} {t x u r : ℝ}
open MaterialPhase

theorem lift_equiv (h : ContDiffAt ℝ ∞ S (t,x))
    (d : HasDerivAt (fun y => S (t,y)) r x) (n : r ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt
      (fun y => (y.1,S y)) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t,x) := by
  have w : DifferentiableAt ℝ (fun s => S (s,x)) t :=
    (h.differentiableAt (by simp)).comp t (f:=fun s => (s,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  let c := deriv (fun s => S (s,x)) t
  let L := triangular c r n
  have l : DifferentiableAt ℝ (fun y => (y.1,S y)) (t,x) :=
    differentiableAt_fst.prodMk (h.differentiableAt (by simp))
  refine ⟨L,l.hasFDerivAt.congr_fderiv ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [MaterialPhase.total l ((hasDerivAt_id' t).prodMk w.hasDerivAt)
    ((hasDerivAt_const x t).prodMk d)]
  change _ = (v.1,c*v.1+r*v.2)
  simp [Prod.smul_mk,c,mul_comm]

theorem transverse (h : ContDiffAt ℝ ∞ S (t,x))
    (d : HasDerivAt (fun y => S (t,y)) r x) (n : r ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt
      (fun y => (S y,y.1)) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t,x) := by
  obtain ⟨L,e⟩ := lift_equiv h d n
  let T := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  exact ⟨L.trans T,T.hasFDerivAt.comp _ e⟩

end

/-! ## Smooth cancellation at a simple spatial zero, twice if needed -/

section
open Departure Departure.Segment Evolution
variable {S H : ℝ × ℝ → ℝ} {z y : ℝ × ℝ} {t x u r : ℝ}

/-- A continuous quotient is smooth if its product with a smooth transverse
function is smooth. Only the spatial partial derivative needs to be nonzero. -/
theorem cancel_simple (h : ContDiffAt ℝ ∞ S (t,x))
    (d : HasDerivAt (fun y => S (t,y)) r x) (n : r ≠ 0)
    (p : ∀ᶠ w in 𝓝 (t,x), ContinuousAt H w)
    (v : ContDiffAt ℝ ∞ (fun y => S y * H y) (t,x)) : ContDiffAt ℝ ∞ H (t,x) := by
  let F (y : ℝ × ℝ) := (S y,y.1)
  have a : ContDiffAt ℝ ∞ F (t,x) := h.prodMk contDiffAt_fst
  obtain ⟨L,e⟩ := transverse h d n
  have k : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let K := a.localInverse e k
  have b : ContDiffAt ℝ ∞ K (F (t,x)) := a.to_localInverse e k
  have m : K (F (t,x)) = (t,x) := a.localInverse_apply_image e k
  have w : ∀ᶠ y in 𝓝 (F (t,x)), F (K y) = y :=
    (a.hasStrictFDerivAt' e k).eventually_right_inverse
  have c : ContDiffAt ℝ ∞ (H ∘ K) (F (t,x)) := by
    apply divide_axis
    · have u : Tendsto K (𝓝 (F (t,x))) (𝓝 (t,x)) := by
        simpa only [m] using b.continuousAt.tendsto
      filter_upwards [u.eventually p,
        (b.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y g f
      exact g.comp f.continuousAt
    have g : ContDiffAt ℝ ∞ (fun y => S y * H y) (K (F (t,x))) := m.symm ▸ v
    apply (g.comp _ b).congr_of_eventuallyEq
    filter_upwards [w] with y i
    exact congrArg (fun z => z * H (K y)) (congrArg Prod.fst i).symm
  apply (c.comp _ a).congr_of_eventuallyEq
  have r : ∀ᶠ y in 𝓝 (t,x), K (F y) = y :=
    (a.hasStrictFDerivAt' e k).eventually_left_inverse
  exact r.mono fun y f => congrArg H f.symm

end

/-! ## Smooth division by the square of a defining function -/

section
open Departure Departure.Segment Evolution
variable {S H : ℝ × ℝ → ℝ} {z y : ℝ × ℝ} {t x u r : ℝ}

theorem cancel_square (h : ContDiffAt ℝ ∞ S (t,x))
    (e : S (t,x)=0 → ∃ r, HasDerivAt (fun y => S (t,y)) r x ∧ r≠0)
    (p : ∀ᶠ w in 𝓝 (t,x), ContinuousAt H w)
    (v : ContDiffAt ℝ ∞ (fun y => S y ^ 2 * H y) (t,x)) : ContDiffAt ℝ ∞ H (t,x) := by
  by_cases n : S (t,x)=0
  · obtain ⟨r,d,z⟩ := e n
    apply cancel_simple h d z p
    have c : ∀ᶠ w in 𝓝 (t,x), ContinuousAt (fun y => S y * H y) w := by
      filter_upwards [p,(h.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
        with w c a
      exact a.continuousAt.mul c
    apply cancel_simple h d z c
    simpa only [pow_two,mul_assoc] using v
  apply (v.div (h.pow 2) (pow_ne_zero _ n)).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne n] with w z
  exact (mul_div_cancel_left₀ _ (pow_ne_zero _ z)).symm

end

end TurnDivision

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TurnDivision.radial_factor
#print axioms MigrationGeometry.Carrier.TurnDivision.near_segments
#print axioms MigrationGeometry.Carrier.TurnDivision.remove_axis
#print axioms MigrationGeometry.Carrier.TurnDivision.divide_axis
#print axioms MigrationGeometry.Carrier.TurnDivision.lift_equiv
#print axioms MigrationGeometry.Carrier.TurnDivision.transverse
#print axioms MigrationGeometry.Carrier.TurnDivision.cancel_simple
#print axioms MigrationGeometry.Carrier.TurnDivision.cancel_square
