import LengthGrowth.ActualFlow.RotatingVolterra

noncomputable section
open Set Metric Filter Topology MeasureTheory

namespace LengthGrowth.RotatingFront.Matching

def radius : ℝ := 1/10^13
def small : ℝ := 1/10^22
theorem radius_pos : 0 < radius := by norm_num [radius]
theorem small_pos : 0 < small := by norm_num [small]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single nominal step on the rescaled time interval [0,1]. The factor
1/8 is included in F. The columns V are only approximate variations. -/
structure Step (F : E → E) where
  q : ℝ → E
  V : ℝ → E →L[ℝ] E
  p : ℝ → E
  W : ℝ → E →L[ℝ] E
  A : ℝ → E →L[ℝ] E
  dq : ∀ t, HasDerivAt q (p t) t
  dV : ∀ u t, HasDerivAt (fun r => V r u) (W t u) t
  cp : Continuous p
  cW : ∀ u, Continuous (fun t => W t u)
  start : ∀ u, V 0 u = u
  size : ∀ t ∈ I, ‖V t‖ ≤ 20
  drift : ∀ t ∈ I, ‖A t‖ ≤ 11/8
  state : ∀ t ∈ I, ‖F (q t)-p t‖ ≤ 1/10^28
  variation : ∀ t ∈ I, ‖(A t).comp (V t) - W t‖ ≤ 1/10^12
  nonlinear : ∀ t ∈ I, ∀ a b : E, ‖a‖ ≤ 3/10^12 → ‖b‖ ≤ 3/10^12 →
    ‖F (q t + a) - F (q t + b) - A t (a-b)‖ ≤ 1/10^11*‖a-b‖

namespace Step
variable {F : E → E} (d : Step F)

def increment (u : E) (v : Path E) (t : ℝ) := d.V t u + weight t • ext v t
def source (u : E) (v : Path E) (t : ℝ) :=
  F (d.q t + d.increment u v t) - d.p t - d.W t u

theorem source_cont (hf : Continuous F) (u : E) (v : Path E) : Continuous (d.source u v) := by
  have cq : Continuous d.q := continuous_iff_continuousAt.mpr fun t => (d.dq t).continuousAt
  have cv : Continuous (fun t => d.V t u) :=
    continuous_iff_continuousAt.mpr fun t => (d.dV u t).continuousAt
  have cw : Continuous weight := by unfold weight; fun_prop
  exact ((hf.comp (cq.add (cv.add (cw.smul (ext_cont v))))).sub d.cp).sub (d.cW u)

variable {u a : E} {v b : Path E} {t : ℝ}

theorem increment_le (ht : t ∈ I) (hu : ‖u‖ ≤ radius) (hv : ‖v‖ ≤ small) :
    ‖d.increment u v t‖ ≤ 3/10^12 := by
  have A := ((d.V t).le_opNorm u).trans
    (mul_le_mul (d.size t ht) hu (norm_nonneg _) (by norm_num))
  have B := mul_le_mul (weight_le ht) ((ext_norm v t).trans hv) (norm_nonneg _) (by norm_num)
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le]
  unfold radius at A
  unfold small at B
  linarith only [A,B]

theorem source_diff (ht : t ∈ I) (hu : ‖u‖ ≤ radius) (ha : ‖a‖ ≤ radius)
    (hv : ‖v‖ ≤ small) (hb : ‖b‖ ≤ small) :
    ‖d.source u v t - d.source a b t‖ ≤
      (3/2 * ‖v-b‖ + 3/10^10 * ‖u-a‖)*weight t := by
  let z := weight t • (ext v t-ext b t)
  let x := d.increment u v t
  let y := d.increment a b t
  have hz : ‖z‖ ≤ weight t*‖v-b‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le]
    exact mul_le_mul_of_nonneg_left (ext_sub _ _ _) (weight_pos _).le
  have xy : x-y = d.V t (u-a) + z := by
    unfold x y increment z
    rw [map_sub,smul_sub]
    abel
  have hxy : ‖x-y‖ ≤ 20*‖u-a‖ + weight t*‖v-b‖ := by
    rw [xy]
    exact (norm_add_le _ _).trans (add_le_add (((d.V t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (d.size t ht) (norm_nonneg _))) hz)
  have h1 := d.nonlinear t ht x y (d.increment_le ht hu hv) (d.increment_le ht ha hb)
  have h2 := ((d.A t).le_opNorm z).trans
    (mul_le_mul (d.drift t ht) hz (norm_nonneg _) (by norm_num))
  have h3 := (((d.A t).comp (d.V t) - d.W t).le_opNorm (u-a)).trans
    (mul_le_mul_of_nonneg_right (d.variation t ht) (norm_nonneg _))
  have eq : d.source u v t - d.source a b t =
      (F (d.q t + x) - F (d.q t + y) - d.A t (x-y)) +
       d.A t z + ((d.A t).comp (d.V t) - d.W t) (u-a) := by
    rw [xy, map_add,sub_apply,ContinuousLinearMap.comp_apply,map_sub (d.W t)]
    unfold source x y
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans
  linarith only [hxy,mul_le_mul_of_nonneg_right (weight_one t) (norm_nonneg (u-a)),
    mul_nonneg (weight_pos t).le (norm_nonneg (v-b)),norm_nonneg (u-a)]

variable [CompleteSpace E]

def improve (hf : Continuous F) (u : E) (v : Path E) :=
  normInt (d.source u v) (d.source_cont hf u v)

theorem improve_difference (hf : Continuous F)
    (hu : ‖u‖ ≤ radius) (ha : ‖a‖ ≤ radius) (hv : ‖v‖ ≤ small) (hb : ‖b‖ ≤ small) :
    ‖d.improve hf u v - d.improve hf a b‖ ≤
      (3/2*‖v-b‖+3/10^10*‖u-a‖)/2 := by
  unfold improve
  rw [normInt_diff]
  exact normInt_bound _ _ (by positivity) (fun _ ht => d.source_diff ht hu ha hv hb)

theorem improve_ball (hf : Continuous F) (hu : ‖u‖ ≤ radius) (hv : ‖v‖ ≤ small) :
    ‖d.improve hf u v‖ ≤ small := by
  have h0 : ‖d.improve hf 0 0‖ ≤ (1/10^28)/2 := by
    apply normInt_bound _ _ (by norm_num)
    intro s hs
    have e : d.source 0 0 s = F (d.q s) - d.p s := by simp [source,increment,ext]
    rw [e]
    exact (d.state s hs).trans (le_mul_of_one_le_right (by norm_num) (weight_one _))
  have diff := d.improve_difference hf hu (u := u) (a := 0) (by simpa using radius_pos.le)
    hv (b := 0) (by simpa using small_pos.le)
  rw [sub_zero,sub_zero] at diff
  unfold radius at hu
  unfold small at hv ⊢
  linarith only [diff,h0,norm_sub_norm_le (d.improve hf u v) (d.improve hf 0 0),hu,hv]

theorem fixed (hf : Continuous F) (hu : ‖u‖ ≤ radius) :
    ∃ v : Path E, ‖v‖ ≤ small ∧ d.improve hf u v = v := by
  apply ball_fixed small_pos.le _ (fun _ h => d.improve_ball hf hu h)
  intro v b hv hb
  have h := d.improve_difference hf hu hu hv hb
  rw [sub_self,norm_zero] at h
  linarith only [h]

end Step
end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Step.fixed
