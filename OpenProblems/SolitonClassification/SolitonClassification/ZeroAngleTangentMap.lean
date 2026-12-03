import SolitonClassification.ZeroAngleFamilyOrientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Set Metric Filter SolitonClassification.Rotating
open scoped Topology
namespace ClosedSimilarity.AxisReturn.ZeroAngle

def clipAngle (t : ℝ) : AngleInterval :=
  ⟨min radius (max (-radius) t),abs_le.mpr ⟨le_min (by norm_num [radius]) (le_max_left _ _),min_le_left _ _⟩⟩

def realBranch (t : ℝ) := branch (clipAngle t)

private theorem clip_id {t : ℝ} (h : |t|≤radius) : (clipAngle t).val=t :=
  min_eq_right (max_le (by norm_num [radius]) (abs_le.mp h).2) |>.trans (max_eq_right (abs_le.mp h).1)

private theorem branch_cont : Continuous realBranch := by
  apply branch_lipschitz.continuous.comp
  apply Continuous.subtype_mk
  exact continuous_const.min (continuous_const.max continuous_id)

def angleTarget (t : ℝ) : Triple := t • Sixfold.basis 2

private theorem zero_residual_along (t : ℝ) : residual 0 (realBranch t)=angleTarget (clipAngle t) := by
  have h:=(branch_spec (clipAngle t)).2.1
  let u:=realBranch t
  have v : rotatingV (seed u) (u 2)=0 := congrFun h 0
  have q : rotatingQ (seed u) (u 2)=0 := congrFun h 1
  have a : rotatingAngle (seed u) (u 2)=(clipAngle t).val := sub_eq_zero.mp (congrFun h 2)
  change residual 0 u=_
  ext i;fin_cases i <;> simp [residual,angleTarget,Sixfold.basis,v,q,a]

/-- The derivative of the selected root solves the true shooting system with
right hand side equal to the unit target-angle variation. -/
theorem realBranch_strictDeriv {t : ℝ} (ht : |t|<radius) :
    ∃v : Triple, HasStrictDerivAt realBranch v t ∧ shotJacobian (realBranch t) v=Sixfold.basis 2 := by
  let u:=realBranch t
  have hu : u∈closedBall center radius := (branch_spec (clipAngle t)).1
  have bij:=regular_on_box hu
  let A:=ContinuousLinearEquiv.ofBijective (shotJacobian u) (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2)
  have coe : (A:Triple →L[ℝ] Triple)=shotJacobian u := ContinuousLinearEquiv.coe_ofBijective ..
  have hf : HasStrictFDerivAt (residual 0) (A:Triple →L[ℝ] Triple) u := by
    rw [coe]
    exact residual_hasStrictFDerivAt 0 (positive_time hu) (by norm_num : (0:ℝ)<1/100)
      (fun s hs=>track_tube wide_track hu hs)
  let g:=hf.localInverse (residual 0) A u
  have eq : residual 0 u=angleTarget t := (zero_residual_along t).trans (congrArg angleTarget (clip_id ht.le))
  have dg : HasStrictFDerivAt g (A.symm:Triple →L[ℝ] Triple) (angleTarget t) :=
    eq ▸ hf.to_localInverse
  have da : HasStrictDerivAt angleTarget (Sixfold.basis 2) t := by
    apply hasStrictDerivAt_pi.mpr
    intro i
    change HasStrictDerivAt (fun x : ℝ=>x*(Sixfold.basis 2 i)) (Sixfold.basis 2 i) t
    simpa using (hasStrictDerivAt_id t).mul_const (Sixfold.basis 2 i)
  have de:=dg.comp_hasStrictDerivAt t da
  have left : ∀ᶠx in 𝓝 t,g (residual 0 (realBranch x))=realBranch x :=
    branch_cont.continuousAt.tendsto hf.eventually_left_inverse
  have near : ∀ᶠx in 𝓝 t,|x|<radius := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have same : realBranch =ᶠ[𝓝 t] (g ∘ angleTarget) := by
    filter_upwards [left,near] with x hx h
    rw [zero_residual_along,clip_id h.le] at hx
    exact hx.symm
  refine ⟨A.symm (Sixfold.basis 2),de.congr_of_eventuallyEq same.symm,?_⟩
  change shotJacobian u _=_
  rw [←coe]
  exact A.apply_symm_apply _

theorem realBranch_derivative {t : ℝ} (ht : |t|<radius) :
    ∃v : Triple, HasDerivAt realBranch v t ∧ shotJacobian (realBranch t) v=Sixfold.basis 2 := by
  obtain ⟨v,d,h⟩:=realBranch_strictDeriv ht
  exact ⟨v,d.hasDerivAt,h⟩

theorem realBranch_length_even (t : ℝ) : realBranch (-t) 2=realBranch t 2 := by
  have eq : clipAngle (-t)=oppositeAngle (clipAngle t) := by
    apply Subtype.ext
    change min radius (max (-radius) (-t))= -(min radius (max (-radius) t))
    simp only [min_def,max_def]
    split_ifs <;> linarith [show (0:ℝ)<radius by norm_num [radius]]
  change branch (clipAngle (-t)) 2=_
  rw [eq,branch_length_even]
  rfl

theorem zero_length_derivative : HasDerivAt (fun t=> realBranch t 2) 0 0 := by
  obtain ⟨v,d,_⟩:=realBranch_derivative (t:=0) (by norm_num [radius])
  have dv:=hasDerivAt_pi.mp d 2
  have dv' : HasDerivAt (fun x=>realBranch x 2) (v 2) (-(0:ℝ)) := by simpa only [neg_zero] using dv
  have di : HasDerivAt (fun x:ℝ=> -x) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
  have neg := dv'.comp 0 di
  have same : HasDerivAt (fun t=>realBranch t 2) (-(v 2)) 0 := by
    simpa only [Function.comp_def,id_eq,mul_neg,mul_one,neg_zero,realBranch_length_even] using neg
  have zero:=dv.unique same
  simpa only [show v 2=0 by linarith] using dv

/-- For fixed tangent winding and reduced fractions with large denominator, the primitive
period differs from the denominator times the Bernoulli period by a quantity tending to zero. -/
theorem period_difference_tends_to_zero (p : ℤ) :
    Tendsto (fun q : ℕ=> (q:ℝ)*(2*realBranch ((p:ℝ)*Real.pi/q) 2)-
      (q:ℝ)*(2*realBranch 0 2)) atTop (𝓝 0) := by
  let a : ℝ := (p:ℝ)*Real.pi
  by_cases hz : a=0
  · simpa only [←show a=(p:ℝ)*Real.pi by rfl,hz,zero_div,sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
  have inputs : Tendsto (fun q : ℕ=>a/(q:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat a,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    exact div_ne_zero hz (by exact_mod_cast Nat.ne_of_gt hq : (q:ℝ)≠0)
  let L:=fun t : ℝ=>realBranch t 2
  have h:=zero_length_derivative.tendsto_slope.comp inputs
  have lim : Tendsto (fun q : ℕ=>(2*a)*slope L 0 (a/(q:ℝ))) atTop (𝓝 0) := by
    simpa only [L,Function.comp_apply,mul_zero] using h.const_mul (2*a)
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
  have hqr : (q:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
  change (2*a)*slope L 0 (a/(q:ℝ))=(q:ℝ)*(2*L (a/(q:ℝ)))-(q:ℝ)*(2*L 0)
  rw [slope_def_field,sub_zero]
  field_simp

#print axioms realBranch_derivative
#print axioms zero_length_derivative
#print axioms period_difference_tends_to_zero
end ClosedSimilarity.AxisReturn.ZeroAngle
