import SolitonClassification.Moduli.Geometry

/-! # A periodic square identity and analytic integration -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def action (p : Signature) :=
  p 0 * ∫ s in (0:ℝ)..p 0,(route p s .k)^2

open ClosedSimilarity.Families

variable {m : Marked} {p : Signature}

/-- Completing the square costs just a periodic derivative. -/
theorem action_flux (a : m.Anchored) (s : ℝ) :
    HasDerivAt (fun t => m.work t-Real.sqrt 2*m.along t)
      ((m.curve.k s^2-Real.sqrt 2)-(m.across s+Real.sqrt 2*m.curve.k s/2)^2) s := by
  apply ((Marked.work_rate a s).sub ((m.along_rate s).const_mul (Real.sqrt 2))).congr_deriv
  rw [a.scale]
  linear_combination (m.curve.k s^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ)≤2)

theorem action_defect (a : m.Anchored) :
    (∫ s in (0:ℝ)..m.curve.period,m.curve.k s^2)-m.curve.period*Real.sqrt 2 =
      ∫ s in (0:ℝ)..m.curve.period,(m.across s+Real.sqrt 2*m.curve.k s/2)^2 := by
  have per : Function.Periodic (fun s => m.work s-Real.sqrt 2*m.along s) m.curve.period := by
    intro s
    simp only [Marked.work,m.curve.periodic_k s,m.curve.periodic_v s,
      m.along_period s,m.across_period s]
  have h := per 0
  simp only [zero_add] at h
  have k := m.curve.continuous_k.fun_pow 2
  have u : Continuous (fun s => m.curve.k s^2-Real.sqrt 2) :=
    k.fun_sub continuous_const
  have v : Continuous (fun s => (m.across s+Real.sqrt 2*m.curve.k s/2)^2) :=
    (m.across_cont.fun_add ((m.curve.continuous_k.const_mul _).div_const _)).fun_pow 2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=m.curve.period)
    (fun t _ => action_flux a t) ((u.fun_sub v).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (u.intervalIntegrable _ _) (v.intervalIntegrable _ _),
    intervalIntegral.integral_sub (k.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,sub_eq_zero.mpr h] at e
  exact sub_eq_zero.mp e

/-- The periodic square identity does not require a preferred starting point. -/
theorem bending_lower_returns (k : p∈returns) :
    p 0*Real.sqrt 2 ≤ ∫ s in (0:ℝ)..p 0,(route p s .k)^2 := by
  obtain ⟨m,a,rfl⟩ := realizes k.1 k.2
  rw [from_anchor a]
  exact sub_nonneg.mp (le_trans (intervalIntegral.integral_nonneg_of_forall
    m.curve.period_pos.le (fun s => sq_nonneg (m.across s+Real.sqrt 2*m.curve.k s/2)))
      (action_defect a).ge)

theorem action_lower_returns (k : p∈returns) :
    Real.sqrt 2*(p 0)^2 ≤ action p := by
  calc
    _ = p 0*(p 0*Real.sqrt 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bending_lower_returns k) k.1.le

theorem action_lower (h : Canonical p) : Real.sqrt 2*(p 0)^2 ≤ action p :=
  action_lower_returns ⟨h.1,h.2.1⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments.Shooting (I H clip J prim J_clip extendLine)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X × ℝ → ℝ}

def coordinate : H := ⟨Subtype.val,continuous_subtype_val⟩
def delay := ContinuousLinearMap.mul ℝ H coordinate

/-- A whole line segment of a real analytic germ depends analytically
on its endpoint as an element of a fixed Banach space. -/
theorem segment (a : AnalyticAt ℝ f 0) :
    ∃ G : X × ℝ → H,AnalyticAt ℝ G 0 ∧
      ∀ᶠ z in 𝓝 0,∀ t : I,G z t=f (z.1,z.2*t.val) := by
  obtain ⟨p,h⟩ := a
  let D : X × ℝ → X × Op H := fun z => (z.1,z.2 • delay)
  have d : AnalyticAt ℝ D 0 :=
    analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)
  have e : D 0=0 := by simp [D]
  refine ⟨value p (1:H) ∘ D,AnalyticAt.comp ?_ d,?_⟩
  · rw [e];exact value_an _ h.radius_pos
  have r : ∀ᶠ z : X × ℝ in 𝓝 0,∀ t∈I,represents f p (z.1,z.2*t) := by
    apply tube isCompact_Icc
    intro t _
    rw [← nhds_prod_eq]
    have b : Continuous (fun y : (X × ℝ) × ℝ => (y.1.1,y.1.2*y.2)) := by fun_prop
    have g := b.tendsto (0,t)
    simp only [Prod.fst_zero,Prod.snd_zero,zero_mul,Prod.mk_zero_zero] at g
    exact g.eventually (original h)
  have j := d.continuousAt.tendsto
  rw [e] at j
  filter_upwards [r,j.eventually (near_good (1:H) h.radius_pos)] with z u v
  intro t
  exact read_value (L:=ContinuousMap.evalCLM ℝ t) (e:=(1:H)) (M:=z.2 • delay)
    (by rfl) (fun w => by change z.2*(t.val*w t)=z.2*t.val*w t;ring) v (u t t.property)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments.Shooting (I H clip J prim J_clip extendLine)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X × ℝ → ℝ}

def average : H →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ (clip 1)).comp J

theorem average_eq (g : H) :
    average g = ∫ t in (0:ℝ)..1,extendLine g t :=
  J_clip g (by constructor <;> norm_num)

theorem short_integral (a : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun z : X × ℝ => ∫ t in (0:ℝ)..z.2,f (z.1,t)) 0 := by
  obtain ⟨G,d,e⟩ := segment a
  have b : AnalyticAt ℝ (fun z : X × ℝ => z.2*average (G z)) 0 :=
    analyticAt_snd.mul ((average.analyticAt _).comp d)
  apply b.congr
  filter_upwards [e] with z i
  have j : average (G z) = ∫ t in (0:ℝ)..1,f (z.1,z.2*t) := by
    rw [average_eq]
    apply intervalIntegral.integral_congr
    intro t u
    rw [uIcc_of_le zero_le_one] at u
    have c : t ∈ I := ⟨by linarith [u.1],by linarith [u.2]⟩
    change G z (clip t)=_
    rw [i,clip,projIcc_of_mem _ c]
  rw [j,←smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left
    (fun t => f (z.1,t)) z.2,mul_zero,mul_one]

theorem local_integral (x : X) (s : ℝ) (a : AnalyticAt ℝ f (x,s)) :
    AnalyticAt ℝ (fun z : X × ℝ => ∫ t in s..z.2,f (z.1,t)) (x,s) := by
  let h := fun z : X × ℝ => f ((x,s)+z)
  have v : AnalyticAt ℝ h 0 := by
    apply AnalyticAt.fun_comp (f:=fun z => (x,s)+z) _ (analyticAt_const.add analyticAt_id)
    simpa
  have w := short_integral v
  let g := fun z : X × ℝ => z-(x,s)
  have c : AnalyticAt ℝ g (x,s) := analyticAt_id.sub analyticAt_const
  have j : g (x,s)=0 := sub_self _
  rw [← j] at w
  apply (w.fun_comp c).congr
  apply Eventually.of_forall
  intro z
  change (∫ t in (0:ℝ)..z.2-s,f (x+(z.1-x),s+t)) = _
  rw [add_sub_cancel,intervalIntegral.integral_comp_add_left (fun t => f (z.1,t)) s,
    add_zero,add_sub_cancel]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments.Shooting (I H clip J prim J_clip extendLine)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X × ℝ → ℝ}

theorem fixed_integral (a : ContDiff ℝ ω f) (u v : ℝ) :
    ContDiff ℝ ω (fun x => ∫ t in u..v,f (x,t)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => AnalyticAt.contDiffAt ?_
  have h (y : X) : Continuous (fun t => f (y,t)) :=
    a.continuous.comp (continuous_const.prodMk continuous_id)
  let R := fun u v : ℝ => AnalyticAt ℝ (fun y => ∫ t in u..v,f (y,t)) x
  refine isPreconnected_univ.induction₂ R ?_ ?_ ?_ (mem_univ u) (mem_univ v)
  · intro s _
    have b := local_integral x s (a.contDiffAt.analyticAt)
    have j := (continuous_const.prodMk continuous_id :
        Continuous (fun t : ℝ => (x,t))).tendsto s
    filter_upwards [mem_nhdsWithin_of_mem_nhds (j.eventually b.eventually_analyticAt)] with t e
    exact AnalyticAt.fun_comp (f:=fun y => (y,t)) (x:=x) e (analyticAt_id.prod analyticAt_const)
  · intro r s t _ _ _ l m
    apply (l.add m).congr
    exact Eventually.of_forall fun y =>
      intervalIntegral.integral_add_adjacent_intervals ((h y).intervalIntegrable r s)
        ((h y).intervalIntegrable s t)
  · intro r s _ _ b
    apply b.neg.congr
    exact Eventually.of_forall fun y => (intervalIntegral.integral_symm _ _).symm

/-- Parameter integration preserves real analyticity even for a moving upper limit. -/
theorem analytic_integral (a : ContDiff ℝ ω f) (u : ℝ) :
    ContDiff ℝ ω (fun z : X × ℝ => ∫ t in u..z.2,f (z.1,t)) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  rintro ⟨x,s⟩
  have b := local_integral x s (a.contDiffAt.analyticAt)
  apply AnalyticAt.contDiffAt
  apply (((fixed_integral a u s).comp contDiff_fst).contDiffAt.analyticAt.add b).congr
  apply Eventually.of_forall
  intro z
  have h : Continuous (fun t => f (z.1,t)) :=
    a.continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable u s)
    (h.intervalIntegrable s z.2)

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.bending_lower_returns
#print axioms ClosedSimilarity.Preparation.action_lower_returns
#print axioms ClosedSimilarity.Preparation.action_defect
#print axioms ClosedSimilarity.Preparation.action_lower
#print axioms ClosedSimilarity.Preparation.segment
#print axioms ClosedSimilarity.Preparation.short_integral
#print axioms ClosedSimilarity.Preparation.local_integral
#print axioms ClosedSimilarity.Preparation.fixed_integral
#print axioms ClosedSimilarity.Preparation.analytic_integral
