import LemniscateSpectrum.Multipliers
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LemniscateSpectrum.LinearSystems
import LemniscateSpectrum.Quarter
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Strict comparison and a real hyperbolic pair for the Hill equation. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

/-- An elementary continuation criterion. Positivity just to the right
of zero can fail only through a zero with nonpositive derivative. -/
theorem stay_positive {f g : ℝ → ℝ} {H : ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    (z : f 0 = 0) (s : 0 < g 0)
    (test : ∀ t ∈ Ioc 0 H, (∀ x ∈ Ioo 0 t, 0 < f x) → f t = 0 → 0 < g t) :
    ∀ x ∈ Ioc (0:ℝ) H, 0 < f x := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have local_inc (t : ℝ) (p : 0 < g t) :
      ∃ a b : ℝ, a<t ∧ t<b ∧ StrictMonoOn f (Icc a b) := by
    obtain ⟨a,b,⟨ha,hb⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (cg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds p))
    refine ⟨a,b,ha,hb,strictMonoOn_of_deriv_pos (convex_Icc _ _) cf.continuousOn ?_⟩
    intro x hx
    rw [interior_Icc] at hx
    rw [(df x).deriv]
    exact k hx
  intro x hx
  by_contra! bad
  obtain ⟨a,b,ha,hb,k⟩ := local_inc 0 s
  have start (t : ℝ) (ht : t ∈ Ioc 0 b) : 0 < f t := by
    rw [← z]
    exact k ⟨ha.le,hb.le⟩ ⟨(ha.trans ht.1).le,ht.2⟩ ht.1
  have bx : b < x := lt_of_not_ge fun h => bad.not_gt (start x ⟨hx.1,h⟩)
  have fb := start b ⟨hb,le_rfl⟩
  have zeros : (Icc b x ∩ f ⁻¹' ({0} : Set ℝ)).Nonempty := by
    obtain ⟨t,h,e⟩ := intermediate_value_Icc' bx.le cf.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f b) from ⟨bad,fb.le⟩)
    exact ⟨t,h,e⟩
  obtain ⟨t,⟨hbt,e⟩,least⟩ := (isCompact_Icc.inter_right
    (isClosed_singleton.preimage cf)).exists_isLeast zeros
  change f t = 0 at e
  have ht : 0 < t := hb.trans_le hbt.1
  have before (y : ℝ) (hy : y ∈ Ioo 0 t) : 0 < f y := by
    rcases le_or_gt y b with k'|k'
    · exact start y ⟨hy.1,k'⟩
    by_contra! h
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc' k'.le cf.continuousOn
      (show (0:ℝ) ∈ Icc (f y) (f b) from ⟨h,fb.le⟩)
    have rt := hr.2.trans_lt hy.2
    exact rt.not_ge (least (show r ∈ Icc b x ∩ f ⁻¹' ({0} : Set ℝ) from
      ⟨⟨hr.1,rt.le.trans hbt.2⟩,er⟩))
  have gt := test t ⟨ht,hbt.2.trans hx.2⟩ before e
  obtain ⟨l,r,hl,hr,u⟩ := local_inc t gt
  obtain ⟨y,hy,yt⟩ := exists_between (max_lt ht hl)
  have fy := before y ⟨(max_lt_iff.mp hy).1,yt⟩
  have lt := u ⟨(max_lt_iff.mp hy).2.le,(yt.trans hr).le⟩ ⟨hl.le,hr.le⟩ yt
  linarith

end

section

/-- The real Hill equation with the potential needed by the third
order factor. The first component is the solution, the second its derivative. -/
structure Wave where
  f : ℝ → ℝ
  y : ℝ → ℝ

namespace Profile
variable {P : ℝ} (Q : Profile P)

def hill (x : ℝ) := -(21/16) * Q.q x ^ 2

structure Solves (F : Wave) : Prop where
  df : ∀ x, HasDerivAt F.f (F.y x) x
  dy : ∀ x, HasDerivAt F.y (Q.hill x * F.f x) x

structure Basis (C S : Wave) : Prop where
  cosine : Q.Solves C
  sine : Q.Solves S
  c0 : C.f 0 = 1
  dc0 : C.y 0 = 0
  s0 : S.f 0 = 0
  ds0 : S.y 0 = 1

def hillMatrix (x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (Q.hill x • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem matrix_cont : Continuous Q.hillMatrix := by
  rw [continuous_clm_apply]
  intro v
  have h := Q.cq
  change Continuous (fun x => (v.2, Q.hill x * v.1))
  unfold hill
  fun_prop

theorem start_wave (a b : ℝ) : ∃ F : Wave, Q.Solves F ∧ F.f 0 = a ∧ F.y 0 = b := by
  let V := LinearODE.solution Q.hillMatrix (a,b)
  have d (x : ℝ) : HasDerivAt V ((V x).2,Q.hill x * (V x).1) x :=
    LinearODE.evolves _ Q.matrix_cont x
  have z : V 0 = (a,b) := LinearODE.initial _ Q.matrix_cont
  refine ⟨⟨fun x => (V x).1,fun x => (V x).2⟩,⟨?_,?_⟩,congrArg Prod.fst z,congrArg Prod.snd z⟩
  · exact fun x => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (d x)
  · exact fun x => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (d x)

theorem basis : ∃ C S, Q.Basis C S := by
  obtain ⟨C,c,a,b⟩ := Q.start_wave 1 0
  obtain ⟨S,s,d,e⟩ := Q.start_wave 0 1
  exact ⟨C,S,c,s,a,b,d,e⟩

variable {Q} {F G : Wave}

theorem Solves.cont (v : Q.Solves F) : Continuous F.f :=
  continuous_iff_continuousAt.mpr fun x => (v.df x).continuousAt

theorem Solves.slope_cont (v : Q.Solves F) : Continuous F.y :=
  continuous_iff_continuousAt.mpr fun x => (v.dy x).continuousAt

theorem Solves.wr (v : Q.Solves F) (w : Q.Solves G) (x : ℝ) :
    F.f x * G.y x - F.y x * G.f x = F.f 0 * G.y 0 - F.y 0 * G.f 0 := by
  let L := fun t => F.f t * G.y t - F.y t * G.f t
  have d (r : ℝ) : HasDerivAt L 0 r := by
    apply (((v.df r).mul (w.dy r)).sub ((v.dy r).mul (w.df r))).congr_deriv
    ring
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => d r) (intervalIntegrable_const (a:=0) (b:=x) (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at k
  exact sub_eq_zero.mp k.symm

theorem Basis.wronskian (b : Q.Basis F G) (x : ℝ) :
    F.f x * G.y x - F.y x * G.f x = 1 := by
  rw [b.cosine.wr b.sine x,b.c0,b.s0,b.dc0,b.ds0]
  ring

theorem Solves.reverse (v : Q.Solves F) :
    Q.Solves ⟨fun x => F.f (P-x),fun x => -F.y (P-x)⟩ := by
  constructor
  · intro x
    apply ((v.df (P-x)).comp x ((hasDerivAt_id' x).const_sub P)).congr_deriv
    simp
  · intro x
    apply ((v.dy (P-x)).neg.comp x ((hasDerivAt_id' x).const_sub P)).congr_deriv
    simp [hill,Q.reflection]

end Profile

end

section

namespace Profile
variable {P : ℝ} {Q : Profile P} {C S : Wave}

namespace Basis

/-- Comparison with -q' uses the oscillator coefficient 3. -/
theorem sine_test (b : Q.Basis C S) {t : ℝ} (ht : t ∈ Ioc 0 (P/2))
    (pos : ∀ x ∈ Ioo 0 t, 0 < S.f x) :
    0 < -Q.p t*S.y t - Q.q t^3*S.f t := by
  let f (x : ℝ) := -Q.p x*S.y x - Q.q x^3*S.f x
  have d (x : ℝ) : HasDerivAt f (-(27/16) * Q.p x * Q.q x^2 * S.f x) x := by
    apply ((((Q.dp x).neg.mul (b.sine.dy x))).sub
      (((Q.dq x).pow 3).mul (b.sine.df x))).congr_deriv
    simp only [Pi.pow_apply, Pi.neg_apply, hill]
    ring
  have k : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have q := Q.left_pos (x:=x) ⟨hx.1.le,hx.2.trans_le ht.2⟩
    have p := Q.decreasing x ⟨hx.1,(hx.2.trans_le ht.2).trans Q.half_lt⟩
    rw [(d x).deriv]
    exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (by norm_num) p)
      (sq_pos_of_pos q)) (pos x hx)
  have l := k (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  simpa only [f,Q.start_p,b.s0,neg_zero,zero_mul,mul_zero,sub_zero] using l

theorem positive_sine (b : Q.Basis C S) :
    ∀ x ∈ Ioc (0:ℝ) (P/2), 0 < S.f x := by
  apply stay_positive b.sine.df b.sine.slope_cont b.s0 (by rw [b.ds0];exact one_pos)
  intro t ht k e
  have p := b.sine_test ht k
  rw [e,mul_zero,sub_zero] at p
  exact pos_of_mul_pos_right p (neg_nonneg.mpr (Q.decreasing t
    ⟨ht.1,ht.2.trans_lt Q.half_lt⟩).le)

theorem positive_slope (b : Q.Basis C S) : 0 < S.y (P/2) := by
  have p := b.sine_test (t:=P/2) ⟨Q.half_pos,le_rfl⟩ fun x hx =>
    b.positive_sine x (Ioo_subset_Ioc_self hx)
  rw [Q.middle,zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul,sub_zero] at p
  exact pos_of_mul_pos_right p (neg_nonneg.mpr (Q.decreasing _ ⟨Q.half_pos,Q.half_lt⟩).le)

theorem ratio (b : Q.Basis C S) : StrictAntiOn (fun x => C.f x / S.f x) (Ioc 0 (P/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (b.cosine.cont.continuousOn.div b.sine.cont.continuousOn fun x hx => (b.positive_sine x hx).ne')
  intro x hx
  have p := b.positive_sine x (interior_subset hx)
  rw [((b.cosine.df x).div (b.sine.df x) p.ne').deriv]
  exact div_neg_of_neg_of_pos (by nlinarith [b.wronskian x]) (sq_pos_of_pos p)

/-- The comparison function q has coefficient 1. -/
theorem negative_cosine (b : Q.Basis C S) : C.f (P/2) < 0 := by
  by_contra! bad
  have u := b.positive_sine _ (right_mem_Ioc.mpr Q.half_pos)
  have e (x : ℝ) (hx : x ∈ Ioo 0 (P/2)) : 0 < C.f x := by
    have r := b.ratio (Ioo_subset_Ioc_self hx) (right_mem_Ioc.mpr Q.half_pos) hx.2
    have v := (lt_div_iff₀ (b.positive_sine x (Ioo_subset_Ioc_self hx))).mp
      ((div_nonneg bad u.le).trans_lt r)
    simpa using v
  let f (x : ℝ) := C.f x * Q.p x - C.y x * Q.q x
  have d (x : ℝ) : HasDerivAt f (5/16 * Q.q x^3 * C.f x) x := by
    apply (((b.cosine.df x).mul (Q.dp x)).sub
      ((b.cosine.dy x).mul (Q.dq x))).congr_deriv
    unfold hill; ring
  have k : StrictMonoOn f (Icc 0 (P/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have a := Q.left_pos (Ioo_subset_Ico_self hx)
    have c := e x hx
    rw [(d x).deriv]
    positivity
  have p := k (left_mem_Icc.mpr Q.half_pos.le)
    (right_mem_Icc.mpr Q.half_pos.le) Q.half_pos
  simp only [f,b.dc0,Q.start_p,Q.middle,mul_zero,zero_mul,sub_zero] at p
  exact (mul_nonpos_of_nonneg_of_nonpos bad
    (Q.decreasing _ ⟨Q.half_pos,Q.half_lt⟩).le).not_gt p

theorem hyperbolic (b : Q.Basis C S) : C.f P = S.y P ∧ C.f P < -1 := by
  have e := b.cosine.wr b.sine.reverse (P/2)
  have f := b.sine.wr b.cosine.reverse (P/2)
  have x := mul_neg_of_neg_of_pos b.negative_cosine b.positive_slope
  simp only [show P-P/2=P/2 by ring,sub_zero,b.c0,b.dc0,b.s0,b.ds0] at e f
  constructor <;> nlinarith [b.wronskian (P/2)]

end Basis
end Profile

end

section

namespace Profile
variable {P : ℝ} {Q : Profile P}

structure Paired (Q : Profile P) where
  F : Wave
  G : Wave
  f : Q.Solves F
  g : Q.Solves G
  m : ℝ
  r : ℝ
  s : ℝ
  nonzero : m ≠ 0
  large : 1 < r^2
  small : s^2 < 1
  inv : r*s = 1
  f₀ : F.f 0 = 1
  g₀ : G.f 0 = 1
  df₀ : F.y 0 = m
  dg₀ : G.y 0 = -m
  f₁ : F.f P = r
  g₁ : G.f P = s
  df₁ : F.y P = r*m
  dg₁ : G.y P = s*(-m)

namespace Basis
variable {C S : Wave}

def slope (C S : Wave) (k : ℝ) : Wave :=
  ⟨fun x => C.f x + k * S.f x, fun x => C.y x + k * S.y x⟩

theorem solves_slope (b : Q.Basis C S) (k : ℝ) : Q.Solves (slope C S k) := by
  constructor
  · exact fun x => (b.cosine.df x).add ((b.sine.df x).const_mul _)
  · intro x
    apply ((b.cosine.dy x).add ((b.sine.dy x).const_mul k)).congr_deriv
    simp only [slope]
    ring

theorem paired (b : Q.Basis C S) : Nonempty (Paired Q) := by
  obtain ⟨eq,neg⟩ := b.hyperbolic
  have cross : C.y P * S.f P = C.f P^2-1 := by nlinarith [b.wronskian P]
  have pos : 0 < C.f P^2-1 := by nlinarith
  have nz : S.f P ≠ 0 := by intro h;rw [h,mul_zero] at cross; linarith
  let d := Real.sqrt (C.f P^2-1)
  let m := -d / S.f P
  let r := C.f P-d
  let s := C.f P+d
  have dp : 0 < d := Real.sqrt_pos.mpr pos
  have d2 : d^2 = C.f P^2-1 := Real.sq_sqrt pos.le
  have mn : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr dp.ne') nz
  have dm : m*S.f P = -d := div_mul_cancel₀ _ nz
  have cy : C.y P = -d*m := by
    apply mul_right_cancel₀ nz
    rw [cross,mul_assoc,dm]
    nlinarith
  have rl : 1 < r^2 := by unfold r; nlinarith
  have inv : r*s = 1 := by unfold r s;nlinarith
  have sl : s^2 < 1 := by
    have k : r^2*s^2 = 1 := by rw [←mul_pow,inv,one_pow]
    nlinarith
  refine ⟨⟨slope C S m,slope C S (-m),b.solves_slope _,b.solves_slope _,
    m,r,s,mn,rl,sl,inv,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp only [slope,b.c0,b.dc0,b.s0,b.ds0,neg_mul,dm,cy,←eq,r,s]; ring

end Basis

theorem paired (Q : Profile P) : Nonempty (Paired Q) := by
  obtain ⟨C,S,h⟩ := Q.basis
  exact h.paired
end Profile

end

end LemniscateSpectrum
