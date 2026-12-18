import SolitonClassification.ImageRigidity.Period

/-! # Isolation using only the unparametrized image -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.HillReturn
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.ImageRigidity

open Real Curve Physical Bernoulli

def argument (s : ℝ) := 2/3*angle lemniscate 0 s
def base := draw lemniscate 0

theorem argument_deriv (s) : HasDerivAt argument (root*q s) s := by
  have j : law (Curve.pitch 0) lemniscate := by rw [pitch_zero.mpr rfl];exact lemniscate_law
  apply ((dangle j 0 s).const_mul (2/3)).congr_deriv
  simp only [amplitude,lemniscate]
  ring

theorem argument_id (s : ℝ) :
    cos (argument s) = q s^2 ∧ sin (argument s) = -root*p s := by
  let D (x) := (cos (argument x) - q x^2)^2 + (sin (argument x) + root*p x)^2
  have u (t) : HasDerivAt D 0 t := by
    apply (((((argument_deriv t).cos.sub ((dq t).pow 2)).pow 2)).add
      ((((argument_deriv t).sin).add ((dp t).const_mul root)).pow 2)).congr_deriv
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    linear_combination 2*(cos (argument t)-q t^2)*p t*q t*root_sq
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=s)
    (fun t _ => u t) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero,show D 0 = 0 by
    simp [D,q0,p0,argument,angle,accumulated],sub_zero] at e
  unfold D at e
  constructor
  · nlinarith [sq_nonneg (sin (argument s)+root*p s)]
  · nlinarith [sq_nonneg (cos (argument s)-q s^2)]

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Real Curve Physical Bernoulli

def form (v : ℝ × ℝ) := (v.1^2+v.2^2)^2-2*(v.1^2-v.2^2)
def standard (s : ℝ) := rotate (π/2) (base.position s)

theorem standard_value (s) : standard s =
    (root*q s*cos (argument s/2),root*q s*sin (argument s/2)) := by
  have j : angle lemniscate 0 s - argument s = argument s/2 := by unfold argument;ring
  obtain ⟨u,v⟩ := argument_id s
  rw [←j,cos_sub,sin_sub,u,v]
  ext <;> simp only [standard,base,rotate,Real.cos_pi_div_two,Real.sin_pi_div_two,position,draw,
    lemniscate] <;> ring_nf
  · linear_combination q s*p s*sin (angle lemniscate 0 s)*root_sq
  · linear_combination -q s*p s*cos (angle lemniscate 0 s)*root_sq

theorem standard_locus (s) : form (standard s) = 0 := by
  rw [standard_value]
  have a := cos_sq_add_sin_sq (argument s/2)
  have c := cos_two_mul (argument s/2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),(argument_id s).1] at c
  simp only [form,mul_pow,root_sq]
  rw [←mul_add,←mul_sub,a]
  have f : cos (argument s/2)^2-sin (argument s/2)^2 = q s^2 := by linarith
  rw [f]
  ring

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Real Curve Physical
variable {c f : Curve} {b : ℝ}

theorem change_axis (h : c.Profile b) (a : ℝ) :
    ∃ g : Curve, g.Profile b ∧ ∀ s, g.position s = rotate a (c.position s) := by
  obtain ⟨t,j⟩ := h.drawn
  refine ⟨draw c.support (a+t),draw_law h.support_law _,fun s => ?_⟩
  have e : c.position s = (draw c.support t).position s :=
    congrArg (fun g : Curve => g.position s) j
  rw [e,rotated,rotated,←rotate_sum]
  simp only [angle,add_assoc]

theorem rotated_back (a : ℝ) (v : ℝ × ℝ) : rotate (-a) (rotate a v) = v := by
  rw [←rotate_sum,neg_add_cancel]
  simp [rotate]

theorem original_shape {a} (u : ∀ s, f.position s = rotate a (c.position s))
    (e : f.bernoulli) : c.bernoulli := by
  obtain ⟨s,t,h⟩ := e
  refine ⟨s,-a+t,fun x => ?_⟩
  rw [rotate_sum,←h,u,rotated_back]

theorem standard_exact (h : c.bernoulli) :
    ∃ a s, ∀ x, rotate a (c.position (s+x)) = standard x := by
  obtain ⟨s,t,h⟩ := h
  refine ⟨π/2-t,s,fun x => ?_⟩
  unfold standard base
  rw [h,←rotate_sum,sub_add_cancel]

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Metric

def gapSq (u v : ℝ × ℝ) := (u.1-v.1)^2+(u.2-v.2)^2

theorem dist_small {u v : ℝ × ℝ} {ε : ℝ} (l : 0 < ε) (p : gapSq u v < ε^2) :
    dist u v < ε := by
  unfold gapSq at p
  rw [dist_eq_norm,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [Prod.fst_sub,Prod.snd_sub]
  constructor
  · nlinarith [sq_abs (u.1-v.1),sq_nonneg (u.2-v.2)]
  · nlinarith [sq_abs (u.2-v.2),sq_nonneg (u.1-v.1)]

theorem locus_small {v} (h : form v = 0) : dist v 0 ≤ 2 := by
  unfold form at h
  have a : v.1^2+v.2^2 ≤ 2^2 := by nlinarith [sq_nonneg v.2]
  rw [dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact square_le a zero_le_two

theorem quartic_control {d : ℝ} (p : 0 < d) :
    ∃ ε > 0, ∀ ⦃u v⦄, form v = 0 → gapSq u v < ε^2 → |form u| ≤ d := by
  have t : Continuous form := by unfold form;fun_prop
  obtain ⟨r,q,w⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℝ × ℝ) 3).uniformContinuousOn_of_continuous t.continuousOn) d p
  refine ⟨min r 1,lt_min q one_pos,?_⟩
  intro u v h k
  obtain ⟨a,j⟩ := lt_min_iff.mp (dist_small (lt_min q one_pos) k)
  have z := locus_small h
  have e := w u (mem_closedBall.mpr (by linarith [dist_triangle u v 0])) v
    (mem_closedBall.mpr (by linarith)) a
  rw [h,Real.dist_eq,sub_zero] at e
  exact e.le

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve

def smallQuartic (c : Curve) (d : ℝ) :=
  ∃ a, ∀ s, |form (rotate a (c.position s))| ≤ d

/-- Each solution point can use its own comparison point, in any order. -/
def nearImage (c : Curve) (ε : ℝ) :=
  ∃ a, ∀ s, ∃ t, gapSq (rotate a (c.position s)) (standard t) < ε^2

theorem rotated_quartic :
    ∃ d > 0, ∀ ⦃c : Curve⦄ ⦃b⦄, c.Profile b → c.closes → smallQuartic c d →
      b = 0 ∧ c.bernoulli := by
  obtain ⟨d,l,h⟩ := quartic_isolation
  refine ⟨d,l,?_⟩
  rintro c b p ⟨L,y,g⟩ ⟨a,j⟩
  obtain ⟨f,k,q⟩ := change_axis p a
  have e : f.closes := ⟨L,y,fun s => by rw [q,q,g s]⟩
  have t : confined f d := by
    intro s
    change |form (f.position s)| ≤ d
    rw [q]
    exact j s
  obtain ⟨z,w⟩ := h k e t
  exact ⟨z,original_shape q w⟩

theorem covers_near {c : Curve} {ε : ℝ} (p : 0 < ε) (h : c.bernoulli) : nearImage c ε := by
  obtain ⟨a,s,y⟩ := standard_exact h
  refine ⟨a,fun t => ⟨t-s,?_⟩⟩
  have e := y (t-s)
  rw [add_sub_cancel] at e
  rw [e]
  simpa [gapSq] using sq_pos_of_pos p

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

/-- Isolation of the Bernoulli image among normalized closed similarities.
The tolerance is uniform in length, covering multiplicity, angular velocity
and curvature. There is no parametrized correspondence in nearImage. -/
theorem image_rigidity :
    ∃ ε > 0, ∃ d > 0, ∀ ⦃c : Curve⦄ ⦃b⦄, c.Profile b → c.closes →
      (nearImage c ε ↔ c.bernoulli) ∧
      (smallQuartic c d ↔ c.bernoulli) ∧
      (c.bernoulli → b = 0) := by
  obtain ⟨d,v,e⟩ := rotated_quartic
  obtain ⟨ε,p,q⟩ := quartic_control v
  refine ⟨ε,p,d,v,?_⟩
  intro c b h u
  have k : nearImage c ε → smallQuartic c d := by
    rintro ⟨a,w⟩
    refine ⟨a,fun s => ?_⟩
    obtain ⟨t,g⟩ := w s
    exact q (standard_locus t) g
  exact ⟨⟨fun z => (e h u (k z)).2,covers_near p⟩,
    ⟨fun z => (e h u z).2,fun z => k (covers_near p z)⟩,
    fun z => (e h u (k (covers_near p z))).1⟩

end ClosedSimilarity.ImageRigidity

#print axioms ClosedSimilarity.ImageRigidity.argument_id
#print axioms ClosedSimilarity.ImageRigidity.standard_value
#print axioms ClosedSimilarity.ImageRigidity.standard_locus
#print axioms ClosedSimilarity.ImageRigidity.change_axis
#print axioms ClosedSimilarity.ImageRigidity.standard_exact
#print axioms ClosedSimilarity.ImageRigidity.quartic_control
#print axioms ClosedSimilarity.ImageRigidity.rotated_quartic
#print axioms ClosedSimilarity.ImageRigidity.covers_near
#print axioms ClosedSimilarity.ImageRigidity.image_rigidity
