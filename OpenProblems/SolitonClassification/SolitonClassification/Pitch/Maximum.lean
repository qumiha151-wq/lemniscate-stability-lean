import SolitonClassification.Pitch.Moments

/-! # Two polynomial primitives bound the dilation current -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

end Orbit

/-- Hypothetical excessive rotation after normalizing maximal stress. -/
structure Regime (a b w : ℝ) : Prop where
  dil : 0 ≤ a
  rel : (10:ℝ)^128*a ≤ w^2
  rot : |b| = w^2
  pos : 0 < w
  upper : w ≤ 10

namespace Regime
variable {a b w : ℝ}

theorem start {z : Orbit a b} (n : z.Normalized) (p : 0 ≤ a) (q : 10^128*a < |b|) :
    ∃ w, Regime a b w := by
  have r : 0 < |b| := lt_of_le_of_lt (by positivity) q
  have m := Real.sqrt_pos.mpr r
  have h := Real.sq_sqrt r.le
  refine ⟨_,p,by linarith,h.symm,m,?_⟩
  nlinarith [n.absolute_rotation p]

variable (r : Regime a b w)
include r

theorem vs : a ≤ w^2 := by linarith [r.rel,r.dil]
theorem w2 : w^2 ≤ 100 := by nlinarith [r.pos,r.upper]
theorem linear : w^2 ≤ 10*w := by nlinarith [r.pos,r.upper]
theorem b_le : |b| ≤ 100 := r.rot.le.trans r.w2
theorem b_lin : |b| ≤ 10*w := r.rot.le.trans r.linear
theorem a_le : a ≤ w := by linarith [r.rel,r.linear,r.pos]
theorem a_one : a ≤ 1 := by linarith [r.rel,r.w2]
theorem neg : Regime a (-b) w := ⟨r.dil,r.rel,by rw [abs_neg,r.rot],r.pos,r.upper⟩

end Regime

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

def backward : Orbit a (-b) where
  k t := z.k (-t)
  v t := -z.v (-t)
  F t := z.F (-t)
  G t := -z.G (-t)
  dk t := by
    simpa only [Function.comp_def,mul_neg,mul_one] using
      (z.dk (-t)).comp t (hasDerivAt_id' t).neg
  dv t := by
    apply (((z.dv (-t)).comp t (hasDerivAt_id' t).neg).neg).congr_deriv
    ring
  dF t := by
    apply ((z.dF (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv
    ring
  dG t := by
    apply (((z.dG (-t)).comp t (hasDerivAt_id' t).neg).neg).congr_deriv
    ring
  period := z.period
  pos := z.pos
  pk t := by simp only [neg_add,←sub_eq_add_neg,z.pk.sub_eq]
  pv t := by simp only [neg_add,←sub_eq_add_neg,z.pv.sub_eq]
  pF t := by simp only [neg_add,←sub_eq_add_neg,z.pF.sub_eq]
  pG t := by simp only [neg_add,←sub_eq_add_neg,z.pG.sub_eq]
  moving := by
    obtain ⟨x,u⟩ := z.moving
    exact ⟨-x,by simpa using u⟩

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

theorem backward_S (s) : z.backward.S s = z.S (-s) := by
  simp [backward,S,u]

theorem backward_D (s) : z.backward.D s = -z.D (-s) := by
  simp [backward,D,u];ring

theorem Normalized.backward {z : Orbit a b} (n : z.Normalized) :
    z.backward.Normalized := by
  obtain ⟨x,h⟩ := n.attains
  refine ⟨fun t => ?_, -x,?_⟩
  · rw [z.backward_S];exact n.le _
  · rw [z.backward_S,neg_neg,h]

theorem dD_high {z : Orbit a b} (n : z.Normalized) (p : 0 ≤ a) (s : ℝ) :
    a*z.u s-z.F s^2 ≤ a := by nlinarith [n.u_le s,sq_nonneg (z.F s)]

theorem rise {z : Orbit a b} (n : z.Normalized) (p : 0 ≤ a)
    {x y : ℝ} (l : x ≤ y) : z.D y-z.D x ≤ a*(y-x) :=
  growth z.dD l (fun s _ => dD_high n p s)

theorem find_force {z : Orbit a b} (n : z.Normalized) (p : 0 ≤ a)
    {x : ℝ} (e : ∀ y, z.D y ≤ z.D x) {T : ℝ} (l : 0 < T) :
    ∃ y ∈ Ioo (x-2*T) (x-T), z.F y^2 ≤ 2*a := by
  obtain ⟨y,h,k⟩ := secant z.dD (show x-2*T < x-T by linarith)
  refine ⟨y,h,?_⟩
  have g := rise n p (show x-T ≤ x by linarith)
  have m := mul_le_mul_of_nonneg_left (n.u_le y) p
  apply le_of_mul_le_mul_right _ l
  linarith [e (x-2*T),mul_le_mul_of_nonneg_right m l.le]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
theorem load_bound (s : ℝ) : |z.load (10^36) s| ≤ 10^39 := by
  have j := abs_le.mp (n.v_le s)
  have v : |z.k s^2| ≤ 2 := by rw [abs_of_nonneg (sq_nonneg _)];exact n.k2 s
  have k := abs_le.mp (product_bound v (n.v_le s))
  have g := abs_le.mp r.b_le
  unfold load
  rw [abs_le]
  constructor <;> linarith

theorem endpoint_bound (s : ℝ) (l : |z.F s| ≤ w) :
    |z.primitive (10^36) s| ≤ 10^38*w := by
  have j := abs_le.mp (product_bound (n.k_le s) l)
  have h : |z.k s^3| ≤ 2^3 := by
    rw [←Real.norm_eq_abs,norm_pow,Real.norm_eq_abs]
    gcongr;exact n.k_le s
  have y := abs_le.mp (product_bound h l)
  have t := abs_le.mp (product_bound r.b_lin (n.v_le s))
  unfold primitive
  rw [abs_le]
  constructor <;> linarith [r.pos]

omit n in
theorem cubic_weight (x : ℝ) :
    w/(2*10^16) ≤ 2*(1+10^36*x^2)*(w/(2*10^16))+b*x := by
  have h : -(10*w*|x|) ≤ b*x :=
    (abs_le.mp (product_bound r.b_lin (le_refl |x|))).1
  have u : 10*|x| ≤ (1:ℝ)/(2*10^16)+10^20*x^2 := by
    nlinarith [sq_nonneg (10^19*|x|-1),sq_abs x]
  linarith [mul_le_mul_of_nonneg_left u r.pos.le]

theorem loading_error (s) :
    -(w^2/(8*10^16)+10^100*z.F s^2) ≤ w*(z.load (10^36) s*z.F s) := by
  have h := (abs_le.mp (product_bound (load_bound n r s) (le_refl |z.F s|))).1
  have v := mul_le_mul_of_nonneg_left h r.pos.le
  have j := sq_nonneg (w-10^56*|z.F s|)
  rw [sub_sq,mul_pow,sq_abs] at j
  norm_num at v j ⊢
  linarith only [v,j,sq_nonneg w,sq_nonneg (z.F s)]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
theorem crest_rate (s : ℝ) (m : w/(2*10^16) ≤ z.D s) :
    w^2/(4*10^16) ≤ w*z.primitiveRate (10^36) s - 10^100*(a*z.u s-z.F s^2) := by
  have i := (cubic_weight r (z.k s)).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*(1+10^36*z.k s^2))) _)
  have q := mul_le_mul_of_nonneg_left i r.pos.le
  have o := loading_error n r s
  have h := r.rel
  have k := mul_le_of_le_one_right r.dil (n.u_le s)
  unfold primitiveRate
  norm_num at h q o ⊢
  linarith only [q,o,h,k,sq_nonneg w]

theorem flat_top {x : ℝ} (p : w/10^16 ≤ z.D x)
    (s : ℝ) (h : s ∈ Icc (x-2*10^60) x) : w/(2*10^16) ≤ z.D s := by
  have u := rise n r.dil h.2
  have j := mul_le_mul_of_nonneg_left h.1 r.dil
  have m := r.rel
  have a := r.linear
  norm_num at p j m ⊢
  linarith only [p,j,m,a,r.pos,u]

theorem force_peak {x} (e : ∀ t, z.D t ≤ z.D x) : |z.F x| ≤ w := by
  have a : IsLocalMax z.D x := Eventually.of_forall e
  have u := a.hasDerivAt_eq_zero (z.dD x)
  have k := mul_le_of_le_one_right r.dil (n.u_le x)
  nlinarith [r.vs,r.pos,sq_abs (z.F x)]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
theorem crest (s : ℝ) : z.D s ≤ w/10^16 := by
  obtain ⟨x,e⟩ := peak (cont z.dD) z.periodic_D z.pos
  apply (e s).trans
  by_contra! h
  have T : 0 < (10:ℝ)^60 := by norm_num
  obtain ⟨y,m,u⟩ := find_force n r.dil e T
  have p : y < x := by linarith [m.2]
  have f : |z.F y| ≤ w := by
    have a := r.rel
    norm_num at a
    nlinarith [r.pos,sq_abs (z.F y),sq_nonneg w]
  have j := abs_le.mp (endpoint_bound n r y f)
  have k := abs_le.mp (endpoint_bound n r x (force_peak n r e))
  obtain ⟨t,v,q⟩ := secant (fun t => ((z.primitive_deriv (10^36) t).const_mul w).sub
    ((z.dD t).const_mul (10^100))) p
  have d := crest_rate n r t (flat_top n r h.le t
    ⟨(lt_trans m.1 v.1).le,v.2.le⟩)
  have l := mul_le_mul_of_nonneg_right d (sub_nonneg.mpr p.le)
  have a := mul_le_mul_of_nonneg_left (show (10:ℝ)^60 ≤ x-y by linarith [m.2])
    (show 0 ≤ w^2/(4*10^16) by positivity)
  have b := mul_le_mul_of_nonneg_left j.1 r.pos.le
  have c := mul_le_mul_of_nonneg_left k.2 r.pos.le
  simp only [Pi.sub_apply] at q
  norm_num at q l a b c
  linarith only [q,l,a,b,c,e y,sq_pos_of_pos r.pos]

theorem small_current (s) : |z.D s| ≤ w/10^16 := by
  have j := crest n.backward r.neg (-s)
  rw [backward_D,neg_neg] at j
  exact abs_le.mpr ⟨by linarith,crest n r s⟩

end Orbit

end ClosedSimilarity.Pitch

#print axioms ClosedSimilarity.Pitch.Orbit.backward
#print axioms ClosedSimilarity.Pitch.Orbit.find_force
#print axioms ClosedSimilarity.Pitch.Orbit.loading_error
#print axioms ClosedSimilarity.Pitch.Orbit.cubic_weight
#print axioms ClosedSimilarity.Pitch.Orbit.crest_rate
#print axioms ClosedSimilarity.Pitch.Orbit.small_current
