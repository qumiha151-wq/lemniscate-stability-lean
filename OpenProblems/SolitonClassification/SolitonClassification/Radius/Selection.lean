import SolitonClassification.Pitch.Theorem

/-! # A linear penalty gives a stress window containing a controlled neighborhood of a load maximizer. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Radius

/-- Constants chosen in terms of a lower bound for the fraction of
normal load at a farthest point. -/
structure Parameters where
  θ : ℝ
  e : ℝ
  K : ℝ
  T : ℝ
  d : ℝ
  pos : 0 < θ
  small : θ ≤ 1
  ep : 0 < e
  contact : 10^12*e ≤ θ^3
  kp : 1 ≤ K
  absorb : 1000 ≤ K*e
  order : K ≤ T
  distance : 100*K ≤ T*e
  dp : 0 < d
  localize : 10^6*T*d ≤ e

namespace Parameters
variable (p : Parameters)

def choose (θ : ℝ) (l : 0 < θ) (m : θ ≤ 1) : Parameters := by
  let e := θ^3/10^12
  have a : 0 < e := by unfold e; positivity
  have u : e ≤ 1 := by unfold e;have h : θ^3 ≤ 1 := pow_le_one₀ l.le m;linarith
  let K := 1000/e
  have g : 1 ≤ K := by unfold K;rw [le_div_iff₀ a];linarith
  let T := 100*K/e
  have t : K ≤ T := by
    unfold T
    rw [le_div_iff₀ a]
    nlinarith
  have b : 0 < T := by linarith
  exact ⟨θ,e,K,T,e/(10^6*T),l,m,a,by unfold e;linarith,g,
    by unfold K;rw [div_mul_cancel₀ _ a.ne'],t,
    by unfold T;rw [div_mul_cancel₀ _ a.ne'],by positivity,
    by rw [mul_div_cancel₀ _ (by positivity : (10:ℝ)^6*T≠0)]⟩

theorem tiny : p.e ≤ 1/10^12 := by
  linarith [p.contact,show p.θ^3 ≤ 1 from pow_le_one₀ p.pos.le p.small]

theorem long : 1 ≤ p.T := p.kp.trans p.order
theorem tp : 0 < p.T := zero_lt_one.trans_le p.long

theorem td : p.T*p.d ≤ p.e/10^6 := by linarith [p.localize]
theorem kd : p.K*p.d ≤ p.e/10^6 :=
  (mul_le_mul_of_nonneg_right p.order p.dp.le).trans p.td
theorem ds : p.d ≤ p.e/10^6 := by nlinarith [p.td,p.long,p.dp]
theorem di : p.d ≤ 1/10^12 := by linarith [p.ds,p.tiny]
theorem one : p.d ≤ 1 := by linarith [p.di]
end Parameters

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s u : ℝ} {p : Parameters} {z : Orbit a b}

def size (z : Orbit a b) (s : ℝ) := Real.sqrt (z.S s)
theorem size_nn (z : Orbit a b) (s) : 0 ≤ size z s := Real.sqrt_nonneg _
theorem size_sq (z : Orbit a b) (s) : size z s ^ 2 = z.S s :=
  Real.sq_sqrt (by unfold Orbit.S;positivity)
theorem size_cont (z : Orbit a b) : Continuous (size z) := (cont z.dS).sqrt

structure Small (z : Orbit a b) (p : Parameters) (H x : ℝ) : Prop where
  a_nn : 0 ≤ a
  one : 1 ≤ H
  cap : ∀ s, size z s ≤ H
  load : ∀ s, z.R s ≤ 1
  equal : z.R x = 1
  large : p.θ ≤ |z.F x|
  hypothesis : (a+|b|)*H ≤ p.d

namespace Small
variable (g : Small z p H x)
include g

theorem sum : a+|b| ≤ p.d :=
  (le_mul_of_one_le_right (add_nonneg g.a_nn (abs_nonneg _)) g.one).trans g.hypothesis

theorem a_d : a ≤ p.d := by linarith [g.sum,abs_nonneg b]
theorem b_d : |b| ≤ p.d := by linarith [g.sum,g.a_nn]

theorem F (s) : |z.F s| ≤ 1 := by
  have j := g.load s
  unfold Orbit.R at j
  nlinarith [sq_abs (z.F s),sq_nonneg (z.G s)]

theorem G (s) : |z.G s| ≤ 1 := by
  have j := g.load s
  unfold Orbit.R at j
  nlinarith [sq_abs (z.G s),sq_nonneg (z.F s)]

theorem rate (s) : |2*(a*z.G s-b*z.F s)| ≤ 2*(a+|b|) := by
  have j := product_bound (le_refl |a|) (g.G s)
  have k := product_bound (le_refl |b|) (g.F s)
  rw [abs_of_nonneg g.a_nn] at j
  rw [abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
  linarith [abs_sub (a*z.G s) (b*z.F s)]
end Small

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s u : ℝ} {p : Parameters} {z : Orbit a b}

theorem oscillate {f f' : ℝ → ℝ} {c : ℝ} (d : ∀ x, HasDerivAt f (f' x) x)
    (m : ∀ x, |f' x| ≤ c) (s t) : |f s-f t| ≤ c*|s-t| := by
  rcases le_total t s with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact oscillation d l (fun x _ => m x)
  · rw [abs_sub_comm,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr l)]
    exact oscillation d l (fun x _ => m x)

theorem Small.close (g : Small z p H x) (l : |s-x| ≤ 6*p.T*H) : 1/2 ≤ z.R s := by
  have v := (oscillate z.dR g.rate s x).trans (mul_le_mul_of_nonneg_left l
    (mul_nonneg zero_le_two (add_nonneg g.a_nn (abs_nonneg _))))
  rw [g.equal,abs_le] at v
  linarith [v.1,mul_le_mul_of_nonneg_left g.hypothesis p.tp.le,p.td,p.tiny]

/-- An elementary point-selection lemma with a distance penalty. -/
theorem penalized {f : ℝ → ℝ} (u : Continuous f) (l : ∀ s, 0 ≤ f s)
    (k : ∀ s, f s ≤ H) (x : ℝ) {c : ℝ} (p : 0 < c) :
    ∃ t, |t-x| ≤ c*f t ∧ ∀ s, c*f s-|s-x| ≤ c*f t-|t-x| := by
  let v := fun t => c*f t-|t-x|
  have a : Continuous v := by unfold v;fun_prop
  have w : 0 ≤ c*H := mul_nonneg p.le ((l x).trans (k x))
  have b : x ∈ Icc (x-c*H) (x+c*H) := ⟨by linarith,by linarith⟩
  obtain ⟨t,_,e⟩ := isCompact_Icc.exists_isMaxOn (nonempty_of_mem b) a.continuousOn
  have d : 0 ≤ v t := by
    have i : v x ≤ v t := e b
    simp only [v,sub_self,abs_zero,sub_zero] at i
    exact (mul_nonneg p.le (l x)).trans i
  refine ⟨t,sub_nonneg.mp d,fun s => ?_⟩
  by_cases j : |s-x| ≤ c*H
  · rw [abs_le] at j
    exact e ⟨by linarith,by linarith⟩
  have o : c*f s ≤ c*H := mul_le_mul_of_nonneg_left (k s) p.le
  exact (sub_nonpos.mpr (o.trans (lt_of_not_ge j).le)).trans d

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s u : ℝ} {p : Parameters} {z : Orbit a b}

/-- All estimates on a patch only require control of the load on that patch. -/
structure Patch (z : Orbit a b) (p : Parameters) (h t : ℝ) : Prop where
  one : 1 ≤ h
  positive : 0 ≤ a
  small_a : a*h ≤ p.d
  small_b : |b| ≤ p.d
  bounded : ∀ s, |s-t| ≤ 4*p.T*h → z.R s ≤ 1
  local_bound : ∀ s, |s-t| ≤ 4*p.T*h → size z s ≤ 2*h
  away : ∀ s, |s-t| ≤ h → 1/2 ≤ z.R s

theorem Small.cones (g : Small z p H x) :
    ∃ h t, h = max 1 (size z t) ∧ Patch z p h x ∧ Patch z p h t := by
  have v : 0 < 4*p.T := mul_pos (by norm_num) p.tp
  obtain ⟨t,s,j⟩ := penalized (size_cont z) (size_nn z) g.cap x v
  let h := max 1 (size z t)
  have k : h ≤ H := max_le g.one (g.cap t)
  have e : 1 ≤ h := le_max_left _ _
  have l : size z t ≤ h := le_max_right _ _
  have r := mul_le_mul_of_nonneg_left l v.le
  have m : a*h ≤ p.d := by
    apply le_trans _ g.hypothesis
    nlinarith [mul_le_mul_of_nonneg_left k g.a_nn,
      mul_nonneg (abs_nonneg b) (show 0 ≤ H by linarith)]
  have d : |t-x| ≤ 4*p.T*H := s.trans (mul_le_mul_of_nonneg_left (g.cap t) v.le)
  have f : H ≤ p.T*H := le_mul_of_one_le_left (by linarith) p.long
  have q : 0 ≤ 4*p.T*H := mul_nonneg v.le (by linarith)
  refine ⟨h,t,rfl,⟨e,g.a_nn,m,g.b_d,fun s _ => g.load s,?_,?_⟩,⟨e,g.a_nn,m,g.b_d,fun s _ => g.load s,?_,?_⟩⟩
  · intro y u
    apply le_of_mul_le_mul_left _ v
    linarith [j y,abs_nonneg (t-x)]
  · intro y u
    apply g.close
    linarith
  · intro y u
    apply le_of_mul_le_mul_left _ v
    linarith [j y,abs_sub_le y t x]
  · intro y u
    apply g.close
    linarith [abs_sub_le y t x]

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

structure Spot (z : Orbit a b) (p : Parameters) (h t : ℝ) : Prop where
  one : 1 ≤ h
  positive : 0 ≤ a
  small_a : a*h ≤ p.d
  small_b : |b| ≤ p.d
  load : z.R t ≤ 1
  stress : size z t ≤ 2*h

theorem Patch.spot (g : Patch z p h t) (u : |s-t| ≤ 4*p.T*h) : Spot z p h s :=
  ⟨g.one,g.positive,g.small_a,g.small_b,g.bounded s u,g.local_bound s u⟩

namespace Spot
variable (g : Spot z p h t)
include g

theorem u : 0 ≤ z.u t ∧ z.u t ≤ 2*h := by
  have k := size_sq z t
  unfold Orbit.S at k
  exact ⟨Orbit.Normalized.u_nn _ _,by nlinarith [g.one,g.stress,size_nn z t,sq_nonneg (z.v t)]⟩
theorem v : |z.v t| ≤ 2*h := by
  have k := size_sq z t
  unfold Orbit.S at k
  nlinarith [g.one,g.stress,size_nn z t,sq_nonneg (z.u t),sq_abs (z.v t)]
theorem k : |z.k t| ≤ 2*h := by
  have d := g.u.2
  unfold Orbit.u at d
  nlinarith [g.one,sq_abs (z.k t)]
theorem F : |z.F t| ≤ 1 := by
  have j := g.load
  unfold Orbit.R at j
  nlinarith [sq_abs (z.F t),sq_nonneg (z.G t)]
theorem G : |z.G t| ≤ 1 := by
  have j := g.load
  unfold Orbit.R at j
  nlinarith [sq_abs (z.G t),sq_nonneg (z.F t)]
theorem au : a*z.u t ≤ 2*p.d := by
  linarith [mul_le_mul_of_nonneg_left g.u.2 g.positive,g.small_a]

theorem coarse : |z.D t| ≤ 6*h := by
  have k := abs_le.mp (product_bound (show |z.u t| ≤ 2*h by rw [abs_of_nonneg g.u.1];exact g.u.2) g.G)
  have v := abs_le.mp (product_bound g.v g.F)
  have u := abs_le.mp (product_bound (g.small_b.trans p.one) g.k)
  rw [Orbit.D,abs_le]
  constructor <;> linarith
end Spot

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

namespace Spot
variable (g : Spot z p h t)
include g

theorem force_product : |z.k t*z.F t| ≤ 2*h := by simpa using product_bound g.k g.F

theorem derivative : a*z.u t-z.F t^2 ≤ 2*p.d := by linarith [g.au,sq_nonneg (z.F t)]

theorem signed_error :
    |b*z.k t+3*z.v t*z.F t| ≤ p.e*h/4 + p.K*h*z.F t^2 := by
  have l : 6*|z.F t| ≤ p.e/8 + p.K*z.F t^2 := by
    apply le_of_mul_le_mul_left _ p.ep
    have k := mul_le_mul_of_nonneg_right p.absorb (sq_nonneg (z.F t))
    have j := sq_nonneg (p.e-24*|z.F t|)
    rw [sub_sq,mul_pow,sq_abs] at j
    linarith [sq_nonneg (z.F t)]
  have v := abs_le.mp (product_bound g.v (le_refl |z.F t|))
  have o := abs_le.mp (product_bound g.small_b g.k)
  have m := g.one
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_right p.ds (show 0 ≤ h by linarith),mul_pos p.ep (show 0 < h by linarith)]

theorem Kv_bound : |z.k t*z.v t| ≤ 4*h^2 := by
  exact (product_bound g.k g.v).trans_eq (by ring)

theorem s_deriv : |2*z.v t*z.F t| ≤ 4*h := by
  rw [mul_assoc,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
  linarith [product_bound g.v g.F]

end Spot

end ClosedSimilarity.Radius

#print axioms ClosedSimilarity.Radius.Parameters.choose
#print axioms ClosedSimilarity.Radius.Parameters.td
#print axioms ClosedSimilarity.Radius.Small.rate
#print axioms ClosedSimilarity.Radius.penalized
#print axioms ClosedSimilarity.Radius.Small.close
#print axioms ClosedSimilarity.Radius.Small.cones
#print axioms ClosedSimilarity.Radius.Spot.coarse
#print axioms ClosedSimilarity.Radius.Spot.signed_error
