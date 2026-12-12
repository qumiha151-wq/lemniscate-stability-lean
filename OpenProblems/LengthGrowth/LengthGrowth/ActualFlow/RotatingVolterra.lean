import LengthGrowth.ActualFlow.TwoEndGrowth
import LengthGrowth.ActualFlow.RotatingImplicit

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped NNReal

namespace LengthGrowth.RotatingFront.Matching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
/-- A fixed point on a norm ball with a uniform coefficient 3/4. -/
theorem ball_fixed {r : ℝ} (hr : 0 ≤ r) (F : E → E)
    (maps : ∀ x, ‖x‖ ≤ r → ‖F x‖ ≤ r)
    (lip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x-F y‖ ≤ 3/4*‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ F x = x := by
  let S := closedBall (0:E) r
  have mem (x : E) : x ∈ S ↔ ‖x‖ ≤ r := by simp [S]
  have h : MapsTo F S S := fun x hx => (mem _).mpr (maps x ((mem x).mp hx))
  let q : ℝ≥0 := ⟨3/4,by norm_num⟩
  have hc : ContractingWith q (h.restrict F S S) := by
    refine ⟨show (3:ℝ)/4 < 1 by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x) (F y) ≤ (3:ℝ)/4 * dist (x:E) (y:E)
    rw [dist_eq_norm,dist_eq_norm]
    exact lip _ _ ((mem _).mp x.property) ((mem _).mp y.property)
  obtain ⟨x,hx,hfix,_⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete h
    (mem_closedBall_self hr) (edist_ne_top _ _)
  exact ⟨x,(mem _).mp hx,hfix.eq⟩

def weight (t : ℝ) : ℝ := 1+4*t^2
theorem weight_one (t : ℝ) : 1 ≤ weight t := by unfold weight; nlinarith [sq_nonneg t]
theorem weight_pos (t : ℝ) : 0 < weight t := zero_lt_one.trans_le (weight_one t)

abbrev I := Icc (0:ℝ) 1

theorem weight_le {t : ℝ} (ht : t ∈ I) : weight t ≤ 5 := by
  unfold weight
  nlinarith only [ht.1,ht.2]

omit [CompleteSpace E] in
/-- A polynomial weight replaces an exponential norm in the local
initial-value problem. It is bounded by five and halves the Volterra norm. -/
theorem integral_bound {f : ℝ → E} {M t : ℝ} (ht : t ∈ I) (hm : 0 ≤ M)
    (bd : ∀ x ∈ I, ‖f x‖ ≤ M*weight x) :
    ‖∫ x in (0:ℝ)..t, f x‖ ≤ M/2*weight t := by
  have hc : Continuous (fun x => M*weight x) := by unfold weight; fun_prop
  have hi : IntervalIntegrable (fun x => M*weight x) volume 0 t := hc.intervalIntegrable 0 t
  apply (intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun x hx => bd x ⟨hx.1.le,hx.2.trans ht.2⟩) hi).trans
  let F (x : ℝ) := M*(x+4*x^3/3)
  have hF (x : ℝ) : HasDerivAt F (M*weight x) x := by
    apply (((hasDerivAt_id' x).add ((((hasDerivAt_id' x).pow 3).const_mul 4).div_const 3)).const_mul M).congr_deriv
    unfold weight
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) ht.1
    (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => hF x) hi]
  have b : t+4*t^3/3 ≤ (1+4*t^2)/2 := by
    nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2),sq_nonneg (4*t-3)]
  unfold F weight
  linarith only [mul_le_mul_of_nonneg_left b hm]

abbrev Path (X : Type*) [TopologicalSpace X] := C(↥I,X)
def ext (v : Path E) (t : ℝ) := v (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem ext_cont (v : Path E) : Continuous (ext v) := v.continuous.comp continuous_projIcc
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem ext_norm (v : Path E) (t : ℝ) : ‖ext v t‖ ≤ ‖v‖ :=
  v.norm_coe_le_norm _
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem ext_sub (v w : Path E) (t : ℝ) : ‖ext v t - ext w t‖ ≤ ‖v-w‖ :=
  ext_norm (v-w) t

def normInt (f : ℝ → E) (hf : Continuous f) : Path E where
  toFun t := (weight t)⁻¹ • ∫ x in (0:ℝ)..(t:ℝ), f x
  continuous_toFun := by
    have hp : Continuous (fun t : ℝ => ∫ x in (0:ℝ)..t, f x) :=
      continuous_iff_continuousAt.mpr fun t =>
        (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
          (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
    have hw : Continuous weight := by unfold weight; fun_prop
    exact ((hw.inv₀ (fun t => (weight_pos t).ne')).smul hp).comp continuous_subtype_val

theorem normInt_bound (f : ℝ → E) (hf : Continuous f) {M : ℝ} (hm : 0 ≤ M)
    (bd : ∀ x ∈ I, ‖f x‖ ≤ M*weight x) : ‖normInt f hf‖ ≤ M/2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖(weight t)⁻¹ • ∫ x in (0:ℝ)..(t:ℝ), f x‖ ≤ M/2
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos _).le),
    inv_mul_le_iff₀ (weight_pos _),mul_comm]
  exact integral_bound t.property hm bd

theorem normInt_diff (f g : ℝ → E) (hf : Continuous f) (hg : Continuous g) :
    normInt f hf - normInt g hg = normInt (fun x => f x-g x) (hf.sub hg) := by
  ext t
  change (weight t)⁻¹ • (∫ x in (0:ℝ)..(t:ℝ), f x) -
    (weight t)⁻¹ • (∫ x in (0:ℝ)..(t:ℝ), g x) = (weight t)⁻¹ • ∫ x in (0:ℝ)..(t:ℝ), f x-g x
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),smul_sub]

theorem normInt_recover (f : ℝ → E) (hf : Continuous f) {t : ℝ} (ht : t ∈ I) :
    weight t • ext (normInt f hf) t = ∫ x in (0:ℝ)..t, f x := by
  have e : projIcc 0 1 zero_le_one t = ⟨t,ht⟩ := by simp [projIcc,ht.1,ht.2]
  unfold ext
  rw [e]
  exact smul_inv_smul₀ (weight_pos t).ne' _

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.normInt_bound
