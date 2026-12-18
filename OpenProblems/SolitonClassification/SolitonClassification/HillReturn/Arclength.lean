import SolitonClassification.HillReturn.Secants

/-! # The physical equation, pitch estimate and change of clock -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

/-- Physical coordinates after fixing the dilation rate at 15/8.
The entries are sqrt(2) k/3, its arclength derivative, X.N/sqrt(2), X.T/2. -/
abbrev Point := ℝ × ℝ × ℝ × ℝ

namespace Physical

def e (y : Point) := y.2.2.1 + y.1^3
def d (y : Point) := y.2.2.2 - y.1*y.2.1
def h (y : Point) := y.2.1^2 + y.1^4/2 - 1/2
def size (y : Point) := max |e y| (max |d y| |h y|)
def w (a : ℝ) (y : Point) := 5/4*e y + a*y.2.2.2
def slope (y : Point) := (1+3*y.1*y.2.2.1)/2
def second (y : Point) := 3/2*(y.2.1*y.2.2.1-3*y.1^2*y.2.2.2)
def motion (a : ℝ) (y : Point) : Point :=
  (y.2.1,-y.1^3-w a y,-3*y.1*y.2.2.2,slope y)

def law (a : ℝ) (Z : ℝ → Point) : Prop := ∀ s, HasDerivAt Z (motion a (Z s)) s
def inside (η : ℝ) (Z : ℝ → Point) : Prop := ∀ s, size (Z s) < η

@[fun_prop] theorem size_cont : Continuous size := by unfold size e d h; fun_prop
@[fun_prop] theorem e_cont : Continuous e := by unfold e; fun_prop
@[fun_prop] theorem d_cont : Continuous d := by unfold d; fun_prop
@[fun_prop] theorem h_cont : Continuous h := by unfold h; fun_prop
@[fun_prop] theorem slope_cont : Continuous slope := by unfold slope; fun_prop

theorem size_nonneg (y) : 0 ≤ size y := (abs_nonneg _).trans (le_max_left _ _)

theorem exact_iff (y) : size y = 0 ↔ e y = 0 ∧ d y = 0 ∧ h y = 0 := by
  rw [le_antisymm_iff,and_iff_left (size_nonneg y)]
  simp only [size,max_le_iff,abs_nonpos_iff]

theorem small {η : ℝ} {y} (u : size y < η) :
    |e y| < η ∧ |d y| < η ∧ |h y| < η := by
  simpa only [size,max_lt_iff] using u

theorem vanishing {y} (u : size y = 0) :
    y.2.2.1 = -y.1^3 ∧ y.2.2.2 = y.1*y.2.1 ∧ 2*y.2.1^2+y.1^4 = 1 := by
  obtain ⟨a,b,c⟩ := (exact_iff y).mp u
  unfold e at a
  unfold d at b
  unfold h at c
  exact ⟨by linarith,by linarith,by linarith⟩

variable {a : ℝ} {Z : ℝ → Point}

namespace law
theorem cont (z : law a Z) : Continuous Z :=
  continuous_iff_continuousAt.mpr fun s => (z s).continuousAt

theorem du (z : law a Z) (s) : HasDerivAt (fun r => (Z r).1) (Z s).2.1 s := (z s).hfst

theorem dv (z : law a Z) (s) :
    HasDerivAt (fun r => (Z r).2.1) (-(Z s).1^3-w a (Z s)) s := (z s).hsnd.hfst

theorem dp (z : law a Z) (s) :
    HasDerivAt (fun r => (Z r).2.2.1) (-3*(Z s).1*(Z s).2.2.2) s := (z s).hsnd.hsnd.hfst

theorem dt (z : law a Z) (s) :
    HasDerivAt (fun r => (Z r).2.2.2) (slope (Z s)) s := (z s).hsnd.hsnd.hsnd

theorem dt₂ (z : law a Z) (s) : HasDerivAt (fun r => slope (Z r)) (second (Z s)) s := by
  apply (((((z.du s).const_mul 3).mul (z.dp s)).const_add 1).div_const 2).congr_deriv
  unfold second;ring

theorem de (z : law a Z) (s) :
    HasDerivAt (fun r => e (Z r)) (-3*(Z s).1*d (Z s)) s := by
  apply ((z.dp s).add ((z.du s).pow 3)).congr_deriv
  unfold d;ring

theorem dd (z : law a Z) (s) :
    HasDerivAt (fun r => d (Z r)) (-h (Z s)+(Z s).1*(3/2 * e (Z s)+w a (Z s))) s := by
  apply ((z.dt s).sub ((z.du s).mul (z.dv s))).congr_deriv
  unfold slope h e
  ring

theorem dh (z : law a Z) (s) :
    HasDerivAt (fun r => h (Z r)) (-2*(Z s).2.1*w a (Z s)) s := by
  apply ((((z.dv s).pow 2).add (((z.du s).pow 4).div_const 2)).sub_const (1/2)).congr_deriv
  ring
end law
end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
open Metric

theorem energy_bounds {y} (b : size y < 1) :
    |y.1| ≤ 2 ∧ |y.2.1| ≤ 2 ∧ y.1^2 ≤ 2 := by
  have k := (abs_lt.mp (small b).2.2).2
  unfold h at k
  have r : y.1^2 ≤ 2 := by
    nlinarith [sq_nonneg y.2.1,sq_nonneg (y.1^2-2)]
  exact ⟨abs_le.mpr (by constructor <;> nlinarith),abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (y.1^2)]),r⟩

theorem bounded {y} (b : size y < 1) : ‖y‖ ≤ 10 := by
  obtain ⟨u,v,_⟩ := energy_bounds b
  obtain ⟨c,f,_⟩ := small b
  have s : |y.2.2.1| ≤ |e y| + |y.1|^3 := by
    calc
      _ = |e y + -(y.1^3)| := by unfold e; ring_nf
      _ ≤ _ := by
        have r := abs_add_le (e y) (-(y.1^3))
        rw [abs_neg,←Real.norm_eq_abs (y.1^3),norm_pow,Real.norm_eq_abs] at r
        exact r
  have t : |y.2.2.2| ≤ |d y| + |y.1| * |y.2.1| := by
    simpa only [d,sub_add_cancel,abs_mul] using (abs_add_le (d y) (y.1*y.2.1))
  have k : |y.1|^3 ≤ 2^3 := by gcongr
  have h : |y.1| * |y.2.1| ≤ 2*2 := by gcongr
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- An elementary compactness principle for estimates which are strict on
the exact orbit. This avoids any quantitative localization threshold. -/
theorem margin {f : Point → ℝ} (hf : Continuous f) (hp : ∀ y, size y = 0 → 0 < f y) :
    ∃ δ > 0, ∀ y, size y < δ → δ ≤ f y := by
  obtain ⟨z,_,m⟩ := (isCompact_closedBall (0:Point) 10).exists_isMinOn
    (nonempty_closedBall.mpr (by norm_num)) (size_cont.max hf).continuousOn
  have k : 0 < max (size z) (f z) := by
    rcases (size_nonneg z).eq_or_lt with h|h
    · exact lt_max_of_lt_right (hp z h.symm)
    · exact lt_max_of_lt_left h
  refine ⟨min 1 (max (size z) (f z)),lt_min one_pos k,fun y hy => ?_⟩
  have u : y ∈ closedBall (0:Point) 10 := by
    rw [mem_closedBall,dist_zero_right]; exact bounded (lt_min_iff.mp hy).1
  exact (le_max_iff.mp ((min_le_right _ _).trans (m u))).resolve_left hy.not_ge

theorem bounded_on_tube {f : Point → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ y, size y < 1 → |f y| ≤ C := by
  obtain ⟨C,m⟩ := (isCompact_closedBall (0:Point) 10).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,fun y h => m y (by rw [mem_closedBall,dist_zero_right]; exact bounded h)⟩

/-- The same statement for arbitrary open conditions involving a small pitch. -/
theorem tube {S : Set (Point × ℝ)} (h : ∀ y, size y = 0 → S ∈ 𝓝 (y,0)) :
    ∃ δ > 0, ∀ y a, size y < δ → |a| < δ → (y,a) ∈ S := by
  let K := closedBall (0:Point × ℝ) 10 \ interior S
  let r (x : Point × ℝ) := max (size x.1) |x.2|
  have c : Continuous r := (size_cont.comp continuous_fst).max continuous_snd.abs
  have k : IsCompact K := (isCompact_closedBall _ _).diff isOpen_interior
  suffices ∃ ε > 0, ∀ x ∈ K, ε ≤ r x by
    obtain ⟨ε,p,l⟩ := this
    refine ⟨min 1 ε,lt_min one_pos p,fun y a u v => ?_⟩
    by_contra b
    have z : (y,a) ∈ K := by
      refine ⟨?_,fun d => b (interior_subset d)⟩
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
      exact max_le (bounded (lt_min_iff.mp u).1) ((lt_min_iff.mp v).1.le.trans (by norm_num))
    exact (l _ z).not_gt (max_lt (lt_min_iff.mp u).2 (lt_min_iff.mp v).2)
  by_cases p : K.Nonempty
  · obtain ⟨⟨y,a⟩,t,b⟩ := k.exists_isMinOn p c.continuousOn
    refine ⟨r (y,a),?_,fun _ u => b u⟩
    by_contra! d
    obtain ⟨j,l⟩ := max_le_iff.mp d
    have v : a = 0 := abs_nonpos_iff.mp l
    subst a
    exact t.2 (mem_interior_iff_mem_nhds.mpr (h y (le_antisymm j (size_nonneg y))))
  · exact ⟨1,one_pos,fun x hx => False.elim (p ⟨x,hx⟩)⟩

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical

/-- The additional boundary term makes the coefficient positive at zeros of t. -/
def weight (y : Point) := y.2.2.2^2 + (slope y ^ 2 + y.2.2.2 * second y) / 8
def residual (y : Point) := y.1*y.2.1*e y/4 - y.1^3*d y - 5/4*e y*d y
def primitive (a : ℝ) (y : Point) :=
  y.2.1*y.2.2.2 - (y.1-y.1^5)/2 - a/8*(y.2.2.2*slope y)

@[fun_prop] theorem weight_cont : Continuous weight := by unfold weight second; fun_prop
@[fun_prop] theorem residual_cont : Continuous residual := by unfold residual; fun_prop
@[fun_prop] theorem primitive_cont (a) : Continuous (primitive a) := by unfold primitive;fun_prop

theorem law.primitive_deriv {a : ℝ} {Z} (z : law a Z) (s) :
    HasDerivAt (fun t => primitive a (Z t)) (residual (Z s) - a*weight (Z s)) s := by
  have j := (z.dv s).mul (z.dt s)
  have k := ((z.du s).sub ((z.du s).pow 5)).div_const 2
  have m := ((z.dt s).mul (z.dt₂ s)).const_mul (a/8)
  apply ((j.sub k).sub m).congr_deriv
  simp only [w,residual,weight,slope,e,d]
  ring

theorem weight_positive (y : Point) (b : size y = 0) : 0 < weight y := by
  obtain ⟨a,t,h⟩ := vanishing b
  have k : second y = -6*y.1^2*y.2.2.2 := by
    rw [second,a,t];ring
  have q : y.1^2 ≤ 1 := by nlinarith [sq_nonneg y.2.1,sq_nonneg (y.1^2-1)]
  have u : 0 < 1-3/4*y.1^2 := by linarith
  have e : weight y = (1-3/4*y.1^2)*y.2.2.2^2 + slope y ^ 2 / 8 := by
    rw [weight,k];ring
  rw [e]
  by_cases s : y.2.2.2 = 0
  · have p : slope y ≠ 0 := by
      intro m
      rw [slope,a] at m
      rcases mul_eq_zero.mp (t.symm.trans s) with b|b
      · rw [b] at m;norm_num at m
      · rw [b] at h
        linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg u.le (sq_nonneg _))
      (div_pos (sq_pos_of_ne_zero p) (by norm_num))
  · exact add_pos_of_pos_of_nonneg (mul_pos u (sq_pos_of_ne_zero s))
      (div_nonneg (sq_nonneg _) (by norm_num))

theorem weight_margin {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ y, size y < δ → δ ≤ ε * weight y - |residual y| := by
  apply margin (by fun_prop)
  intro y b
  obtain ⟨a,d',_⟩ := (exact_iff y).mp b
  have e : residual y = 0 := by simp [residual,a,d']
  rw [e,abs_zero,sub_zero]
  exact mul_pos he (weight_positive y b)

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

/-- A bounded primitive precludes a uniform lower bound on the derivative. -/
theorem bounded_primitive {F G : ℝ → ℝ} {δ C : ℝ} (d : 0 < δ)
    (h : ∀ x, HasDerivAt F (G x) x) (b : ∀ x, |F x| ≤ C) (k : ∀ x, δ ≤ G x) : False := by
  have u (t : ℝ) : HasDerivAt (fun s => F s - δ * s) (G t - δ) t := by
    simpa using! (h t).sub ((hasDerivAt_id' t).const_mul δ)
  have m := monotone_of_deriv_nonneg (fun t => (u t).differentiableAt)
    (fun t => by rw [(u t).deriv];exact sub_nonneg.mpr (k t))
  have c := (abs_nonneg _).trans (b 0)
  let T := (2*C+1)/δ
  have t : 0 ≤ T := by unfold T;positivity
  have a : δ*T=2*C+1 := mul_div_cancel₀ _ d.ne'
  have v : F 0 - δ*0 ≤ F T - δ*T := m t
  linarith [(abs_le.mp (b 0)).1,(abs_le.mp (b T)).2]

namespace Physical

theorem small_pitch {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ {a : ℝ} {Z}, law a Z → inside η Z → |a| < ε := by
  obtain ⟨δ,p,b⟩ := weight_margin he
  refine ⟨min 1 δ,lt_min one_pos p,?_⟩
  intro a Z z v
  obtain ⟨C,h⟩ := bounded_on_tube (primitive_cont a)
  have k (s) : |primitive a (Z s)| ≤ C := h _ (lt_min_iff.mp (v s)).1
  have m (s) := b _ (lt_min_iff.mp (v s)).2
  have w (s) : 0 < weight (Z s) := by
    apply pos_of_mul_pos_right _ he.le
    linarith [m s,abs_nonneg (residual (Z s))]
  rw [abs_lt]
  constructor
  · by_contra! e
    apply bounded_primitive p z.primitive_deriv k
    intro s
    linarith [mul_le_mul_of_nonneg_right e (w s).le,m s,neg_le_abs (residual (Z s))]
  · by_contra! e
    apply bounded_primitive p (fun s => (z.primitive_deriv s).neg)
      (fun s => show |-primitive a (Z s)| ≤ C by rw [abs_neg];exact k s)
    intro s
    linarith [mul_le_mul_of_nonneg_right e (w s).le,m s,le_abs_self (residual (Z s))]

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
open Real

def rad (y : Point) := √(√(2*y.2.1^2+y.1^4))
def X (y : Point) := y.1 / rad y
def Y (y : Point) := y.2.1 / rad y^2
def nu (a : ℝ) (y : Point) := rad y + y.1 * w a y / rad y^3

@[fun_prop] theorem rad_cont : Continuous rad := by unfold rad;fun_prop
theorem fourth (y : Point) : rad y ^ 4 = 2*y.2.1^2+y.1^4 := by
  unfold rad
  have u : 0 ≤ 2*y.2.1^2+y.1^4 := by positivity
  conv_lhs => arg 2; change (2:ℕ)*2
  rw [pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt u]

theorem unit {y : Point} (b : size y = 0) : rad y = 1 := by
  simp [rad,(vanishing b).2.2]

theorem oval {y} (r : 0 < rad y) : 2*Y y^2 + X y^4 = 1 := by
  unfold X Y
  field_simp
  exact (fourth y).symm

theorem unit_speed {y} (b : size y = 0) : nu 0 y = 1 := by
  simp [nu,unit b,w,((exact_iff y).mp b).1]

theorem regular_tube {r : ℝ} (p : 0 < r) :
    ∃ η > 0, ∀ a Z, law a Z → inside η Z →
      |a| < r ∧ ∀ s, size (Z s) < r ∧ |rad (Z s)-1| < r ∧
      0 < rad (Z s) ∧ 1/2 < nu a (Z s) ∧ nu a (Z s) < 2 := by
  let S : Set (Point × ℝ) :=
    {v | |rad v.1-1| < r ∧ 0 < rad v.1 ∧ 1/2 < nu v.2 v.1 ∧ nu v.2 v.1 < 2}
  have m (y) (hy : size y = 0) : S ∈ 𝓝 (y,0) := by
    have n := unit hy
    have q := unit_speed hy
    have u : ContinuousAt (fun z : Point × ℝ => rad z.1) (y,0) := by fun_prop
    have k : ContinuousAt (fun z : Point × ℝ => nu z.2 z.1) (y,0) := by
      unfold nu w
      fun_prop (disch := simp [n])
    exact inter_mem ((u.sub continuousAt_const).abs (Iio_mem_nhds (by simpa [n] using p)))
      (inter_mem (u (Ioi_mem_nhds (by simp [n]))) (inter_mem
        (k (Ioi_mem_nhds (by norm_num [q]))) (k (Iio_mem_nhds (by norm_num [q])))))
  obtain ⟨δ,t,h⟩ := tube m
  obtain ⟨l,u,k⟩ := small_pitch (lt_min p t)
  refine ⟨min l (min r δ),lt_min u (lt_min p t),fun a Z z b => ?_⟩
  have w := k z (fun s => (lt_min_iff.mp (b s)).1)
  refine ⟨(lt_min_iff.mp w).1,fun s => ?_⟩
  have f := lt_min_iff.mp (lt_min_iff.mp (b s)).2
  exact ⟨f.1,h (Z s) a f.2 (lt_min_iff.mp w).2⟩

structure Good (a : ℝ) (Z : ℝ → Point) : Prop where
  evolves : law a Z
  pos : ∀ s, 0 < rad (Z s)
  low : ∀ s, 1/2 < nu a (Z s)
  high : ∀ s, nu a (Z s) < 2

theorem prepare {r : ℝ} (p : 0 < r) :
    ∃ η > 0, ∀ a Z, law a Z → inside η Z →
      Good a Z ∧ |a| < r ∧ ∀ s, size (Z s) < r ∧ |rad (Z s)-1| < r := by
  obtain ⟨η,hη,k⟩ := regular_tube p
  refine ⟨η,hη,fun a Z z t => ?_⟩
  obtain ⟨v,m⟩ := k a Z z t
  exact ⟨⟨z,fun s => (m s).2.2.1,fun s => (m s).2.2.2.1,fun s => (m s).2.2.2.2⟩,
    v,fun s => ⟨(m s).1,(m s).2.1⟩⟩

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Bernoulli

theorem q0 : q 0 = 1 := profile.start
theorem p0 : p 0 = 0 := profile.start_p
theorem qP : q P = -1 := profile.finish
theorem pP : p P = 0 := profile.end_p
theorem cq : Continuous q := profile.cq
theorem cp : Continuous p := profile.cp
theorem sq_bound (x) : q x^2 ≤ 1 := by
  nlinarith [energy x,sq_nonneg (p x),sq_nonneg (q x^2-1)]

theorem attain {x y : ℝ} (h : 2*y^2+x^4=1) : ∃ t, q t = x ∧ p t = y := by
  have e : x^2 ≤ 1 := by nlinarith [sq_nonneg y,sq_nonneg (x^2-1)]
  have k : x ∈ Icc (q P) (q 0) := by rw [qP,q0]; constructor <;> nlinarith
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' pos.le cq.continuousOn k
  have g := energy t
  rw [ht] at g
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show p t^2 = y^2 from by linarith) with a|a
  · exact ⟨t,ht,a⟩
  · have c : q (P-t) = -q t := profile.reflection t
    have d : p (P-t) = p t := profile.p_reflect t
    refine ⟨P-t+P,?_,?_⟩
    rw [q_anti,c,ht,neg_neg]
    rw [p_anti,d,a,neg_neg]

theorem before {t : ℝ} (h : t ∈ Ioo 0 (2*P)) : q t < 1 := by
  rcases le_or_gt t P with c|c
  · rw [←q0]
    exact profile.falling (left_mem_Icc.mpr pos.le) ⟨h.1.le,c⟩ h.1
  · have k : t-P ∈ Ico 0 P := by constructor <;> linarith [h.2]
    have s : q P < q (t-P) :=
      profile.falling (Ico_subset_Icc_self k) (right_mem_Icc.mpr pos.le) k.2
    rw [qP] at s
    rw [←sub_add_cancel t P,q_anti]
    linarith

end Bernoulli

/-- A nonnegative function satisfying a two-sided Grönwall bound
cannot leave zero in either time direction. -/
theorem cannot_depart {D W : ℝ → ℝ} {x K : ℝ}
    (n : ∀ t, 0 ≤ D t) (z : D x = 0) (d : ∀ t, HasDerivAt D (W t) t)
    (b : ∀ t, |W t| ≤ K*D t) (t : ℝ) : D t = 0 := by
  have a (k : ℝ) (s : ℝ) :
      HasDerivAt (fun u => Real.exp (k*u) * D u) (Real.exp (k*s)*(k*D s + W s)) s := by
    apply ((((hasDerivAt_id' s).const_mul k).exp).mul (d s)).congr_deriv
    ring
  rcases le_total x t with u|u
  · have k := antitone_of_deriv_nonpos (fun s => (a (-K) s).differentiableAt) (fun s => by
      rw [(a (-K) s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(abs_le.mp (b s)).2]))
    have v : Real.exp (-K*t)*D t ≤ Real.exp (-K*x)*D x := k u
    rw [z,mul_zero] at v
    exact le_antisymm (nonpos_of_mul_nonpos_right v (Real.exp_pos _)) (n t)
  · have k := monotone_of_deriv_nonneg (fun s => (a K s).differentiableAt) (fun s => by
      rw [(a K s).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (b s)).1]))
    have v : Real.exp (K*t)*D t ≤ Real.exp (K*x)*D x := k u
    rw [z,mul_zero] at v
    exact le_antisymm (nonpos_of_mul_nonpos_right v (Real.exp_pos _)) (n t)

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical.Good
variable {a : ℝ} {Z : ℝ → Point} (z : Good a Z)
include z

theorem nu_pos (s) : 0 < nu a (Z s) := lt_trans (by norm_num) (z.low s)

theorem cnu : Continuous (fun t => nu a (Z t)) := by
  have c := z.evolves.cont
  unfold nu w
  fun_prop (disch := intro t; exact pow_ne_zero _ (z.pos t).ne')

theorem dr (s) : HasDerivAt (fun t => rad (Z t))
    (-(Z s).2.1*w a (Z s) / rad (Z s)^3) s := by
  have a0 := z.pos s
  have h : 0 < 2*(Z s).2.1^2 + (Z s).1^4 := (fourth (Z s)) ▸ pow_pos a0 4
  have t := (((z.evolves.dv s).pow 2).const_mul 2).add ((z.evolves.du s).pow 4)
  have k := (t.sqrt h.ne').sqrt (Real.sqrt_pos.mpr h).ne'
  apply k.congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply]
  have u : √(2*(Z s).2.1^2 + (Z s).1^4) = rad (Z s)^2 := (Real.sq_sqrt (by positivity)).symm
  change _ / (2*rad (Z s)) = _
  rw [u]
  field_simp
  ring

theorem dX (s) : HasDerivAt (fun t => X (Z t)) (nu a (Z s)*Y (Z s)) s := by
  apply ((z.evolves.du s).div (z.dr s) (z.pos s).ne').congr_deriv
  unfold nu Y
  have h := z.pos s
  field_simp
  ring

theorem dY (s) : HasDerivAt (fun t => Y (Z t)) (-nu a (Z s)*X (Z s)^3) s := by
  apply ((z.evolves.dv s).div ((z.dr s).pow 2) (pow_ne_zero _ (z.pos s).ne')).congr_deriv
  simp only [Pi.pow_apply,nu,X]
  have h := z.pos s
  field_simp
  linear_combination -w a (Z s) * rad (Z s) * fourth (Z s)

end Physical.Good

namespace Physical

theorem defect_rate {x q y p n : ℝ} (a : x^2 ≤ 1) (b : q^2 ≤ 1)
    (k : 0 < n) (l : n < 2) :
    |2*(x-q)*(n*y - n*p) + 2*(y-p)*(-n*x^3 - -n*q^3)| ≤
       8 * ((x-q)^2 + (y-p)^2) := by
  have h : |1 - x^2 - x*q - q^2| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-q),sq_nonneg (x+q),sq_nonneg q,sq_nonneg x]
  have t : |2*(x-q)*(y-p)| ≤ (x-q)^2 + (y-p)^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x-q+(y-p)),sq_nonneg (x-q-(y-p))]
  rw [show 2*(x-q)*(n*y - n*p) + 2*(y-p)*(-n*x^3 - -n*q^3) =
    n*(1-x^2-x*q-q^2)*(2*(x-q)*(y-p)) by ring,abs_mul,abs_mul,abs_of_pos k]
  apply (mul_le_mul (mul_le_mul l.le h (abs_nonneg _) (by norm_num)) t (abs_nonneg _)
    (by norm_num)).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

/-- The integral of a continuous strictly positive speed, bounded away from
zero, gives a global change of clock. -/
theorem clock_exists {g : ℝ → ℝ} {c : ℝ} (a : Continuous g) (p : 0 < c)
    (h : ∀ s, c ≤ g s) (v : ℝ) :
    ∃ X : ℝ ≃o ℝ, X 0 = v ∧ ∀ s, HasDerivAt X (g s) s := by
  let F (s : ℝ) := v + ∫ x in (0:ℝ)..s, g x
  have d (s) : HasDerivAt F (g s) s :=
    (intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable _ _)
      (a.stronglyMeasurableAtFilter _ _) a.continuousAt).const_add _
  have z : F 0 = v := by simp [F]
  have m := strictMono_of_deriv_pos (f:=F) (fun t => by rw [(d t).deriv];exact p.trans_le (h t))
  have u (s) : HasDerivAt (fun t => F t - c*t) (g s - c) s := by
    simpa using! (d s).sub ((hasDerivAt_id' s).const_mul c)
  have k := monotone_of_deriv_nonneg (fun t => (u t).differentiableAt)
    (fun t => by rw [(u t).deriv];exact sub_nonneg.mpr (h _))
  have b : Continuous F := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have r : Function.Surjective F := by
    intro x
    let t := (x-v)/c
    have q : c*t=x-v := mul_div_cancel₀ _ p.ne'
    have i := k (min_le_right t 0)
    have j := k (le_max_right t 0)
    simp only [z,mul_zero,sub_zero] at i j
    exact intermediate_value_univ (min t 0) (max t 0) b
      (show x ∈ _ from ⟨by linarith [mul_le_mul_of_nonneg_left (min_le_left t 0) p.le],
        by linarith [mul_le_mul_of_nonneg_left (le_max_left t 0) p.le]⟩)
  exact ⟨m.orderIsoOfSurjective F r,z,d⟩

theorem inv_clock {F : ℝ ≃o ℝ} {g : ℝ → ℝ}
    (h : ∀ s, HasDerivAt F (g s) s) (k : ∀ s, 0 < g s) (x : ℝ) :
    HasDerivAt F.symm (g (F.symm x))⁻¹ x :=
  HasDerivAt.of_local_left_inverse (F.symm.continuous.continuousAt (x:=x)) (h (F.symm x))
    (k _).ne' (Eventually.of_forall F.apply_symm_apply)

namespace Physical
open Bernoulli

structure Clock {a : ℝ} {Z} (z : Good a Z) where
  S : ℝ ≃o ℝ
  ds : ∀ x, HasDerivAt S (nu a (Z (S x)))⁻¹ x
  first : ∀ x, X (Z (S x)) = q x
  next : ∀ x, Y (Z (S x)) = p x

namespace Good
variable {a : ℝ} {Z : ℝ → Point} (z : Good a Z)

include z in
theorem lift (F : ℝ ≃o ℝ) (k : ∀ s, HasDerivAt F (nu a (Z s)) s)
    (u : X (Z 0) = q (F 0)) (v : Y (Z 0) = p (F 0)) (s : ℝ) :
    X (Z s) = q (F s) ∧ Y (Z s) = p (F s) := by
  let A (t : ℝ) := X (Z t) - q (F t)
  let B (t : ℝ) := Y (Z t) - p (F t)
  let D (t : ℝ) := A t^2+B t^2
  let f (t : ℝ) := nu a (Z t)
  let U (t : ℝ) := f t * Y (Z t) - f t * p (F t)
  let V (t : ℝ) := -f t * X (Z t)^3 - -f t * q (F t)^3
  have a1 (t) : HasDerivAt A (U t) t := by
    apply ((z.dX t).sub ((dq (F t)).comp t (k t))).congr_deriv
    unfold U f;ring
  have a2 (t) : HasDerivAt B (V t) t := by
    apply ((z.dY t).sub ((dp (F t)).comp t (k t))).congr_deriv
    unfold V f;ring
  have d (t) : HasDerivAt D (2*A t*U t + 2*B t*V t) t := by
    apply (((a1 t).pow 2).add ((a2 t).pow 2)).congr_deriv
    ring
  have t (x) : X (Z x)^2 ≤ 1 := by
    nlinarith [oval (z.pos x),sq_nonneg (Y (Z x)),sq_nonneg (X (Z x)^2-1)]
  have r := cannot_depart (x:=0) (K:=8) (fun x => show 0 ≤ D x by unfold D;positivity)
    (by simp [D,A,B,u,v]) d (fun x => defect_rate (t x) (sq_bound _) (z.nu_pos x) (z.high x)) s
  unfold D at r
  have e : A s = 0 := by nlinarith [sq_nonneg (B s)]
  have j : B s = 0 := by nlinarith [sq_nonneg (A s)]
  exact ⟨sub_eq_zero.mp e,sub_eq_zero.mp j⟩

theorem clock : Nonempty (Clock z) := by
  obtain ⟨l,h,g⟩ := attain (oval (z.pos 0))
  obtain ⟨F,u,d⟩ := clock_exists z.cnu (by norm_num : (0:ℝ)<1/2) (fun t => (z.low t).le) l
  have k := z.lift F d (by rw [u,h]) (by rw [u,g])
  refine ⟨⟨F.symm,inv_clock d z.nu_pos,?_,?_⟩⟩
  · intro x; rw [(k _).1,F.apply_symm_apply]
  · intro x; rw [(k _).2,F.apply_symm_apply]

end Good
end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli

/-- The oscillator phase is reset every P, with alternating signs. -/
@[ext] structure Frame where
  start : ℝ
  sign : ℝ
  unit : sign^2 = 1
  fq : ∀ t, q (start+t) = sign*q t
  fp : ∀ t, p (start+t) = sign*p t

namespace Frame

def base : Frame := ⟨0,1,by simp,by simp,by simp⟩
instance : Nonempty Frame := ⟨base⟩

def advance (i : Frame) : Frame where
  start := i.start + P
  sign := -i.sign
  unit := by rw [neg_sq,i.unit]
  fq t := by rw [add_right_comm,q_anti,i.fq,neg_mul]
  fp t := by rw [add_right_comm,p_anti,i.fp,neg_mul]

def retreat (i : Frame) : Frame where
  start := i.start - P
  sign := -i.sign
  unit := by rw [neg_sq,i.unit]
  fq t := by
    have k := q_anti (i.start-P+t)
    rw [show i.start-P+t+P = i.start+t by ring,i.fq] at k
    rw [neg_mul,neg_eq_iff_eq_neg.mpr k]
  fp t := by
    have k := p_anti (i.start-P+t)
    rw [show i.start-P+t+P = i.start+t by ring,i.fp] at k
    rw [neg_mul,neg_eq_iff_eq_neg.mpr k]

def perm : Equiv.Perm Frame where
  toFun := advance
  invFun := retreat
  left_inv i := by ext <;> simp [advance,retreat]
  right_inv i := by ext <;> simp [advance,retreat]

theorem abs_sign (i : Frame) : |i.sign| = 1 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show i.sign ^ 2 = (1:ℝ)^2 by rw [i.unit,one_pow]) with h|h
  · simp [h]
  · simp [h]

end Frame

namespace Physical

def encode (σ a : ℝ) (y : Point) : State := (rad y-1,σ*e y,d y,σ*a)

def decode (σ x : ℝ) (v : State) : Point :=
  let u := σ * Phase.amp v * q x
  let j := σ * Phase.amp v^2 * p x
  (u, j, σ*v.2.1-u^3, Phase.tan profile x v)

theorem amp_encode (σ a y) : Phase.amp (encode σ a y) = rad y := by
  simp [Phase.amp,encode]

theorem encode_small {r a : ℝ} {y} (i : Frame)
    (k : |a| < r) (u : size y < r) (v : |rad y-1| < r) :
    ‖encode i.sign a y‖ < r := by
  simp only [encode,Prod.norm_def,Real.norm_eq_abs,abs_mul,i.abs_sign,one_mul,max_lt_iff]
  exact ⟨v,(small u).1,(small u).2.1,k⟩

theorem encode_same (a : ℝ) (i : Frame) (y) :
    encode i.sign a y = Phase.flip (encode i.advance.sign a y) := by
  simp [encode,Frame.advance,Phase.flip]

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical.Clock
variable {a : ℝ} {Z : ℝ → Point} {b : Good a Z} (C : Clock b) (i : Frame)

def point (x : ℝ) := Z (C.S (i.start+x))
def state (x : ℝ) := encode i.sign a (C.point i x)

theorem rad_pos (x) : 0 < rad (C.point i x) := b.pos _
theorem nu_pos (x) : 0 < nu a (C.point i x) := b.nu_pos _

theorem read_u (x) : (C.point i x).1 = i.sign * rad (C.point i x) * q x := by
  have v : (C.point i x).1 / rad (C.point i x) = i.sign * q x :=
    (C.first _).trans (i.fq x)
  rw [(div_eq_iff (C.rad_pos i x).ne').mp v];ring

theorem read_v (x) : (C.point i x).2.1 = i.sign * rad (C.point i x)^2 * p x := by
  have v : (C.point i x).2.1 / rad (C.point i x)^2 = i.sign * p x :=
    (C.next _).trans (i.fp x)
  rw [(div_eq_iff (pow_ne_zero _ (C.rad_pos i x).ne')).mp v];ring

theorem read_t (x) : Phase.tan profile x (C.state i x) = (C.point i x).2.2.2 := by
  rw [state,Phase.tan,amp_encode]
  change d (C.point i x) + rad (C.point i x)^3*q x*p x = _
  rw [d,C.read_u,C.read_v]
  linear_combination -rad (C.point i x)^3*q x*p x * i.unit

theorem read_force (x) : Phase.push profile x (C.state i x) = i.sign * w a (C.point i x) := by
  rw [Phase.push,C.read_t]
  simp only [w,state,encode]
  ring

theorem read_speed (x) : Phase.speed profile x (C.state i x) = nu a (C.point i x) := by
  rw [Phase.speed,C.read_force]
  have t : Phase.amp (C.state i x) = rad (C.point i x) := amp_encode _ _ _
  rw [t,nu,C.read_u]
  change _ + q x * _ / _ = _
  have m := C.rad_pos i x
  field_simp

theorem readback (x) : decode i.sign x (C.state i x) = C.point i x := by
  have t : Phase.amp (C.state i x) = rad (C.point i x) := amp_encode _ _ _
  simp only [decode,C.read_t,t,←C.read_u,←C.read_v]
  have m : i.sign * (C.state i x).2.1 = e (C.point i x) := by
    change i.sign * (i.sign * e _) = _
    rw [←mul_assoc,←pow_two,i.unit,one_mul]
  rw [m,e,add_sub_cancel_right]

theorem amp_lift (x) : Phase.amp (C.state i x) = rad (C.point i x) := amp_encode _ _ _

theorem read_h (x) : Phase.quart (rad (C.point i x)) * (C.state i x).1 =
    h (C.point i x) := by
  change Phase.quart (rad (C.point i x)) * (rad (C.point i x)-1) = _
  unfold Phase.quart h
  linear_combination (fourth (C.point i x))/2

theorem time_deriv (x) :
    HasDerivAt (fun t => C.S (i.start+t)) (nu a (C.point i x))⁻¹ x := by
  apply ((C.ds (i.start+x)).comp x ((hasDerivAt_id' x).const_add i.start)).congr_deriv
  simp [point]

end Physical.Clock

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical

def accumulated (Z : ℝ → Point) (s : ℝ) := ∫ t in (0:ℝ)..s, (Z t).1
def meanPart (x : ℝ) := ∫ t in (0:ℝ)..x, q t

theorem law.accumulated_deriv {a : ℝ} {Z : ℝ → Point} (b : law a Z) (s) :
    HasDerivAt (accumulated Z) (Z s).1 s :=
  intervalIntegral.integral_hasDerivAt_right (b.cont.fst.intervalIntegrable _ _)
    (b.cont.fst.stronglyMeasurableAtFilter _ _) b.cont.fst.continuousAt

theorem meanPart_deriv (x) : HasDerivAt meanPart (q x) x :=
  intervalIntegral.integral_hasDerivAt_right (cq.intervalIntegrable _ _)
    (cq.stronglyMeasurableAtFilter _ _) cq.continuousAt

theorem mean_zero : meanPart P = 0 := by
  have k := intervalIntegral.integral_comp_sub_left (a:=0) (b:=P) q P
  have e : ∀ t, q (P-t) = -q t := profile.reflection
  simp only [e,sub_self,sub_zero,intervalIntegral.integral_neg] at k
  unfold meanPart
  linarith

namespace Clock
variable {a : ℝ} {Z : ℝ → Point} {b : Good a Z} (C : Clock b) (i : Frame)

def theta (x : ℝ) :=
  i.sign * (accumulated Z (C.S (i.start+x)) - accumulated Z (C.S i.start)) - meanPart x

def piece (x : ℝ) : Aug := (C.state i x,C.theta i x)

theorem dl (x) : HasDerivAt (fun t => (C.state i t).1)
    (Phase.rhs profile x (C.state i x)).1 x := by
  have k := C.time_deriv i x
  have f := (b.dr (C.S (i.start+x))).comp x k
  apply (f.sub_const 1).congr_deriv
  change -(C.point i x).2.1 * w a (C.point i x) / rad (C.point i x)^3 *
    (nu a (C.point i x))⁻¹ = _
  simp only [Phase.rhs,C.read_v,C.amp_lift,C.read_speed,C.read_force]
  have r := C.rad_pos i x
  have v := C.nu_pos i x
  change _ = -p x * _ / _
  field_simp

theorem de (x) : HasDerivAt (fun t => (C.state i t).2.1)
    (Phase.rhs profile x (C.state i x)).2.1 x := by
  have f := (b.evolves.de (C.S (i.start+x))).comp x (C.time_deriv i x)
  apply (f.const_mul i.sign).congr_deriv
  change i.sign * (-3*(C.point i x).1*d (C.point i x)*(nu a (C.point i x))⁻¹) = _
  simp only [Phase.rhs,C.read_u,C.amp_lift,C.read_speed]
  change _ = -3 * _ * q x * d (C.point i x) / _
  linear_combination -3 * rad (C.point i x)*q x*d (C.point i x)*(nu a (C.point i x))⁻¹ * i.unit

theorem dd (x) : HasDerivAt (fun t => (C.state i t).2.2.1)
    (Phase.rhs profile x (C.state i x)).2.2.1 x := by
  have f := (b.evolves.dd (C.S (i.start+x))).comp x (C.time_deriv i x)
  apply f.congr_deriv
  change (-h (C.point i x)+(C.point i x).1*(3/2 * e (C.point i x)+w a (C.point i x)))*
    (nu a (C.point i x))⁻¹ = _
  simp only [Phase.rhs,C.read_u,C.amp_lift,C.read_speed,C.read_force,neg_mul,C.read_h]
  change _ = (-h (C.point i x) + rad (C.point i x) * q x *
    (3/2 * (i.sign * e (C.point i x))+_)) / _
  ring

theorem dTheta (x) : HasDerivAt (C.theta i) (Phase.turn profile x (C.state i x)) x := by
  have f := (b.evolves.accumulated_deriv (C.S (i.start+x))).comp x (C.time_deriv i x)
  apply (((f.sub_const (accumulated Z (C.S i.start))).const_mul i.sign).sub
    (meanPart_deriv x)).congr_deriv
  have r : Phase.regular profile x (C.state i x) := by
    rw [Phase.regular,C.amp_lift,C.read_speed]
    exact ⟨C.rad_pos i x,C.nu_pos i x⟩
  have k := Phase.turn_identity profile r
  rw [C.amp_lift,C.read_speed] at k
  change rad (C.point i x)*q x/_ = q x + _ at k
  change i.sign * ((C.point i x).1 * (nu a (C.point i x))⁻¹) - q x = _
  rw [C.read_u]
  linear_combination k + rad (C.point i x) * q x * (nu a (C.point i x))⁻¹ * i.unit

theorem piece_deriv (x) :
    HasDerivAt (C.piece i) (Phase.field profile x (C.piece i x).1) x :=
  ((C.dl i x).prodMk ((C.de i x).prodMk ((C.dd i x).prodMk
    (hasDerivAt_const x (i.sign*a))))).prodMk (C.dTheta i x)

end Clock
end Physical

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Physical.law.de
#print axioms ClosedSimilarity.HillReturn.Physical.law.dd
#print axioms ClosedSimilarity.HillReturn.Physical.law.dh
#print axioms ClosedSimilarity.HillReturn.Physical.margin
#print axioms ClosedSimilarity.HillReturn.Physical.tube
#print axioms ClosedSimilarity.HillReturn.Physical.law.primitive_deriv
#print axioms ClosedSimilarity.HillReturn.Physical.weight_margin
#print axioms ClosedSimilarity.HillReturn.Physical.small_pitch
#print axioms ClosedSimilarity.HillReturn.Physical.prepare
#print axioms ClosedSimilarity.HillReturn.Bernoulli.attain
#print axioms ClosedSimilarity.HillReturn.Bernoulli.before
#print axioms ClosedSimilarity.HillReturn.cannot_depart
#print axioms ClosedSimilarity.HillReturn.Physical.Good.dY
#print axioms ClosedSimilarity.HillReturn.Physical.defect_rate
#print axioms ClosedSimilarity.HillReturn.Physical.Good.clock
#print axioms ClosedSimilarity.HillReturn.Physical.encode_same
#print axioms ClosedSimilarity.HillReturn.Physical.Clock.readback
#print axioms ClosedSimilarity.HillReturn.Physical.Clock.read_speed
#print axioms ClosedSimilarity.HillReturn.Physical.Clock.piece_deriv
