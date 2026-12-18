import SolitonClassification.HillReturn.Reconstruction

/-! # Plane curves, reflection axes, rational turns and exact closure -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

open Real

/-- A normalized smooth similarity profile. We keep the minimal jet needed
for the arclength equations. Its center is the origin. -/
@[ext] structure Curve where
  x : ℝ → ℝ
  y : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  k : ℝ → ℝ
  v : ℝ → ℝ

namespace Curve
def normal (c : Curve) (s : ℝ) := -c.x s*c.B s + c.y s*c.A s
def tangential (c : Curve) (s : ℝ) := c.x s*c.A s + c.y s*c.B s
def position (c : Curve) (s : ℝ) : ℝ × ℝ := (c.x s,c.y s)

structure Profile (c : Curve) (b : ℝ) : Prop where
  unit : ∀ s, c.A s^2 + c.B s^2 = 1
  dx : ∀ s, HasDerivAt c.x (c.A s) s
  dy : ∀ s, HasDerivAt c.y (c.B s) s
  dA : ∀ s, HasDerivAt c.A (-c.k s*c.B s) s
  dB : ∀ s, HasDerivAt c.B (c.k s*c.A s) s
  dk : ∀ s, HasDerivAt c.k (c.v s) s
  equation : ∀ s, HasDerivAt c.v
    (-(c.k s)^3/2 - 15/8*(c.normal s + b*c.tangential s)) s

variable {b : ℝ} {c : Curve}

namespace Profile
theorem dN (h : c.Profile b) (s) :
    HasDerivAt c.normal (-c.k s * c.tangential s) s := by
  apply (((h.dx s).neg.mul (h.dB s)).add ((h.dy s).mul (h.dA s))).congr_deriv
  simp only [tangential,Pi.neg_apply]
  ring

theorem dT (h : c.Profile b) (s) :
    HasDerivAt c.tangential (1+c.k s*c.normal s) s := by
  apply (((h.dx s).mul (h.dA s)).add ((h.dy s).mul (h.dB s))).congr_deriv
  unfold normal
  linear_combination h.unit s

theorem coordinates (h : c.Profile b) (s) :
    c.x s = c.tangential s*c.A s - c.normal s*c.B s ∧
    c.y s = c.tangential s*c.B s + c.normal s*c.A s := by
  unfold tangential normal
  constructor
  · linear_combination -c.x s * h.unit s
  · linear_combination -c.y s * h.unit s

end Profile

def root := Real.sqrt 2
theorem root_sq : root^2 = 2 := Real.sq_sqrt (by norm_num)
theorem root_pos : 0 < root := Real.sqrt_pos.mpr (by norm_num)
theorem root_ne : root ≠ 0 := root_pos.ne'

def amplitude := 3*root/2
theorem amplitude_pos : 0 < amplitude := by unfold amplitude; have := root_pos; positivity
def pitch (b : ℝ) := 5*root/4*b

def support (c : Curve) (s : ℝ) : Point :=
  (root/3*c.k s,root/3*c.v s,root/2*c.normal s,c.tangential s/2)

theorem pitch_zero {b} : pitch b = 0 ↔ b = 0 := by
  simp [pitch,root_ne]

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical
variable {c : Curve} {b L : ℝ}

theorem Profile.support_law (f : c.Profile b) : law (pitch b) c.support := by
  intro s
  have u := (f.dk s).const_mul (root/3)
  have v := (f.equation s).const_mul (root/3)
  have p := (f.dN s).const_mul (root/2)
  have t := (f.dT s).div_const 2
  apply (u.prodMk (v.prodMk (p.prodMk t))).congr_deriv
  simp only [support,motion,w,e,Physical.slope,pitch,Prod.mk.injEq]
  exact ⟨trivial,by linear_combination root*c.k s^3/12 * root_sq,by ring,
    by linear_combination -c.k s*c.normal s/4 * root_sq⟩

theorem derivative_period {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (p : Function.Periodic f L) : Function.Periodic g L := by
  intro x
  have w : (fun t => f (t+L)) = f := funext p
  have d := (h (x+L)).comp_add_const x L
  rw [w] at d
  exact d.unique (h x)

theorem Profile.state_period (h : c.Profile b) (p : Function.Periodic c.position L) :
    Function.Periodic c.A L ∧ Function.Periodic c.B L ∧ Function.Periodic c.support L := by
  have x : Function.Periodic c.x L := fun s => congrArg Prod.fst (p s)
  have y : Function.Periodic c.y L := fun s => congrArg Prod.snd (p s)
  have a := derivative_period h.dx x
  have d := derivative_period h.dy y
  have r := derivative_period h.dA a
  have v := derivative_period h.dB d
  have k : Function.Periodic c.k L := by
    intro s
    have m : -c.k (s+L)*c.B (s+L) = -c.k s*c.B s := r s
    have n : c.k (s+L)*c.A (s+L) = c.k s*c.A s := v s
    rw [d s] at m
    rw [a s] at n
    linear_combination c.A s * n - c.B s * m - (c.k (s+L)-c.k s) * h.unit s
  have w := derivative_period h.dk k
  refine ⟨a,d,fun s => ?_⟩
  simp only [support,tangential,normal,k s,w s,x s,y s,a s,d s]

theorem recover (c : Curve) (s) :
    amplitude * (c.support s).1 = c.k s ∧
    amplitude * (c.support s).2.1 = c.v s ∧
    root * (c.support s).2.2.1 = c.normal s ∧
    2*(c.support s).2.2.2 = c.tangential s := by
  simp only [amplitude,support]
  exact ⟨by linear_combination c.k s/2 * root_sq,by linear_combination c.v s/2 * root_sq,
    by linear_combination c.normal s/2 * root_sq,by ring⟩

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real
variable {Z : ℝ → Point} {b : ℝ}

def angle (Z : ℝ → Point) (a x : ℝ) := a + amplitude * accumulated Z x

def draw (Z : ℝ → Point) (a : ℝ) : Curve where
  x s := 2*(Z s).2.2.2*cos (angle Z a s) - root*(Z s).2.2.1*sin (angle Z a s)
  y s := 2*(Z s).2.2.2*sin (angle Z a s) + root*(Z s).2.2.1*cos (angle Z a s)
  A s := cos (angle Z a s)
  B s := sin (angle Z a s)
  k s := amplitude * (Z s).1
  v s := amplitude * (Z s).2.1

theorem projections (Z : ℝ → Point) (a s : ℝ) :
    (draw Z a).normal s = root * (Z s).2.2.1 ∧
    (draw Z a).tangential s = 2 * (Z s).2.2.2 := by
  simp only [normal,tangential,draw]
  exact ⟨by linear_combination root * (Z s).2.2.1 * cos_sq_add_sin_sq (angle Z a s),
    by linear_combination 2 * (Z s).2.2.2 * cos_sq_add_sin_sq (angle Z a s)⟩

theorem read_draw (Z : ℝ → Point) (a : ℝ) : (draw Z a).support = Z := by
  funext s
  rw [support,(projections Z a s).1,(projections Z a s).2]
  simp only [draw,amplitude]
  ext
  · linear_combination (Z s).1/2 * root_sq
  · linear_combination (Z s).2.1/2 * root_sq
  · linear_combination (Z s).2.2.1/2 * root_sq
  · ring

theorem dangle (z : law (pitch b) Z) (a x) :
    HasDerivAt (angle Z a) (amplitude * (Z x).1) x :=
  ((z.accumulated_deriv x).const_mul amplitude).const_add a

theorem draw_law (z : law (pitch b) Z) (a : ℝ) : (draw Z a).Profile b := by
  have c (s) := (Real.hasDerivAt_cos _).comp s (dangle z a s)
  have d (s) := (Real.hasDerivAt_sin _).comp s (dangle z a s)
  constructor
  · exact fun x => cos_sq_add_sin_sq _
  · intro s
    apply ((((z.dt s).const_mul 2).mul (c s)).sub
      (((z.dp s).const_mul root).mul (d s))).congr_deriv
    simp only [Function.comp_apply,Physical.slope,amplitude,draw]
    linear_combination -(3/2)*(Z s).1*(Z s).2.2.1*cos (angle Z a s) * root_sq
  · intro s
    apply ((((z.dt s).const_mul 2).mul (d s)).add
      (((z.dp s).const_mul root).mul (c s))).congr_deriv
    simp only [Function.comp_apply,Physical.slope,amplitude,draw]
    linear_combination -(3/2)*(Z s).1*(Z s).2.2.1*sin (angle Z a s) * root_sq
  · intro s
    apply (c s).congr_deriv
    simp only [draw]; ring
  · intro s
    apply (d s).congr_deriv
    simp only [draw]; ring
  · exact fun s => (z.du s).const_mul amplitude
  · intro s
    rw [(projections Z a s).1,(projections Z a s).2]
    apply ((z.dv s).const_mul amplitude).congr_deriv
    simp only [draw,w,e,pitch,amplitude]
    linear_combination (27/16*root*(Z s).1^3-15/8*b*(Z s).2.2.2) * root_sq

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real
variable {Z : ℝ → Point} {b : ℝ} {c g : Curve}

theorem direction {u v : ℝ} (h : u^2+v^2=1) : ∃ a, cos a = u ∧ sin a = v := by
  have x : -1 ≤ u := by nlinarith [sq_nonneg v]
  have y : u ≤ 1 := by nlinarith [sq_nonneg v]
  have z : sin (arccos u) = |v| := by rw [sin_arccos,show 1-u^2=v^2 by linarith,sqrt_sq_eq_abs]
  rcases le_total 0 v with a|a
  · exact ⟨arccos u,cos_arccos x y,z.trans (abs_of_nonneg a)⟩
  · exact ⟨-arccos u,by rw [cos_neg,cos_arccos x y],by rw [sin_neg,z,abs_of_nonpos a,neg_neg]⟩

theorem same_direction (f : c.Profile b) (h : g.Profile b) (w : c.k = g.k)
    (u : c.A 0 = g.A 0) (v : c.B 0 = g.B 0) :
    c.A = g.A ∧ c.B = g.B := by
  let E (s : ℝ) := (c.A s-g.A s)^2 + (c.B s-g.B s)^2
  have d (t) : HasDerivAt E 0 t := by
    apply ((((f.dA t).sub (h.dA t)).pow 2).add (((f.dB t).sub (h.dB t)).pow 2)).congr_deriv
    simp only [w,Pi.sub_apply]
    ring
  have e (s : ℝ) : (c.A s-g.A s)^2 + (c.B s-g.B s)^2 = 0 := by
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=s)
      (fun t _ => d t) (intervalIntegrable_const (c:=(0:ℝ)))
    rw [intervalIntegral.integral_zero,show E 0 = 0 by simp [E,u,v],sub_zero] at k
    exact k.symm
  constructor
  · funext t; nlinarith [e t,sq_nonneg (c.B t-g.B t)]
  · funext t; nlinarith [e t,sq_nonneg (c.A t-g.A t)]

theorem cos_zero (Z a) : (draw Z a).A 0 = cos a := by simp [draw,angle,accumulated]
theorem sin_zero (Z a) : (draw Z a).B 0 = sin a := by simp [draw,angle,accumulated]

theorem Profile.drawn (h : c.Profile b) : ∃ a, c = draw c.support a := by
  obtain ⟨a,u,v⟩ := direction (h.unit 0)
  have k : c.k = (draw c.support a).k := funext fun s => (recover c s).1.symm
  have r : c.v = (draw c.support a).v := funext fun s => (recover c s).2.1.symm
  obtain ⟨f,g⟩ := same_direction h (draw_law h.support_law a) k
    (by rw [cos_zero,u]) (by rw [sin_zero,v])
  refine ⟨a,?_⟩
  apply Curve.ext _ _ f g k r
  · funext s
    rw [(h.coordinates s).1,f,g]
    simp only [draw,(recover c s).2.2.1,(recover c s).2.2.2]
  · funext s
    rw [(h.coordinates s).2,f,g]
    simp only [draw,(recover c s).2.2.1,(recover c s).2.2.2]

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real

/-- Total turn on the shortest support circuit. -/
def alpha (Z : ℝ → Point) (s t : ℝ) := 2 * amplitude * opening Z s t

def aligned (u : ℝ) : Prop := ∃ m : ℤ, (m:ℝ)*(2*π)=u

variable {u v L s t a : ℝ} {Z : ℝ → Point} {c : Curve}

theorem aligned_iff : aligned (u-v) ↔ cos u = cos v ∧ sin u = sin v := by
  constructor
  · rintro ⟨m,b⟩
    rw [show u = v + m*(2*π) by linarith,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
    exact ⟨rfl,rfl⟩
  · rintro ⟨e,f⟩
    apply (cos_eq_one_iff (u-v)).mp
    rw [cos_sub,e,f,←pow_two,←pow_two,cos_sq_add_sin_sq]

theorem angle_multiple (z : law 0 Z) (k : Passage Z s t) (x a : ℝ) (n : ℕ) :
    angle Z a (x+n*span s t) - angle Z a x = n*alpha Z s t := by
  have h := k.multiple_turn z x n
  unfold angle alpha
  unfold opening at h ⊢
  linear_combination amplitude * h

theorem draw_period (z : law 0 Z) (k : Passage Z s t) (a : ℝ) (l : 0 ≤ L) :
    Function.Periodic (draw Z a).position L ↔
      ∃ n : ℕ, L = n*span s t ∧ aligned (n*alpha Z s t) := by
  constructor
  · intro p
    have b : law (pitch 0) Z := by rwa [pitch_zero.mpr rfl]
    obtain ⟨u,v,r⟩ := (draw_law b a).state_period p
    rw [read_draw] at r
    obtain ⟨n,d⟩ := (k.returns z l).mp (r s)
    subst L
    refine ⟨n,rfl,?_⟩
    rw [←angle_multiple z k 0 a n,aligned_iff]
    exact ⟨u 0,v 0⟩
  · rintro ⟨n,rfl,h⟩ x
    rw [←angle_multiple z k x a n,aligned_iff] at h
    have v := period_nat (k.period z) n x
    simp only [position,draw,v,h.1,h.2]

theorem Profile.period_iff (h : c.Profile 0) (k : Passage c.support s t) (l : 0 ≤ L) :
    Function.Periodic c.position L ↔
      ∃ n : ℕ, L = n*span s t ∧ aligned (n*alpha c.support s t) := by
  obtain ⟨a,e⟩ := h.drawn
  have u := h.support_law
  rw [pitch_zero.mpr rfl] at u
  exact (congrArg (fun g : Curve => Function.Periodic g.position L) e).to_iff.trans (draw_period u k a l)

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real
variable {c : Curve} {Z : ℝ → Point} {s t : ℝ}

def based (c : Curve) : Prop := c.A 0 = 1 ∧ c.B 0 = 0
def member (η β : ℝ) (c : Curve) : Prop :=
  c.Profile 0 ∧ inside η c.support ∧ based c ∧
    ∃ L, Passage c.support 0 L ∧ alpha c.support 0 L = β

theorem draw_based (Z) : based (draw Z 0) := by simp [based,cos_zero,sin_zero]

theorem pure (h : law 0 Z) : (draw Z 0).Profile 0 := by
  apply draw_law
  rwa [pitch_zero.mpr rfl]

theorem Profile.original (h : c.Profile 0) : law 0 c.support := by
  have t := h.support_law
  rwa [pitch_zero.mpr rfl] at t

theorem Profile.based_draw (h : c.Profile 0) (k : based c) : c = draw c.support 0 := by
  have v : c.k = (draw c.support 0).k := funext fun s => (recover c s).1.symm
  have r : c.v = (draw c.support 0).v := funext fun s => (recover c s).2.1.symm
  have a := draw_based c.support
  obtain ⟨f,g⟩ := same_direction h (pure h.original) v (k.1.trans a.1.symm) (k.2.trans a.2.symm)
  apply Curve.ext _ _ f g v r
  · funext x
    rw [(h.coordinates x).1,f,g]
    simp only [draw,(recover c x).2.2.1,(recover c x).2.2.2]
  · funext x
    rw [(h.coordinates x).2,f,g]
    simp only [draw,(recover c x).2.2.1,(recover c x).2.2.2]

theorem opening_eq {Y : ℝ → Point} {u v} (a : alpha Z s t = alpha Y u v) :
    opening Z s t = opening Y u v :=
  mul_left_cancel₀ (mul_pos two_pos amplitude_pos).ne' a

theorem unique_based {η β : ℝ} (k : classified η) {f g : Curve}
    (u : member η β f) (v : member η β g) : f = g := by
  obtain ⟨h,i,m,L,p,a⟩ := u
  obtain ⟨z,j,n,T,q,d⟩ := v
  have e := (k.2 h.original i p z.original j q (opening_eq (a.trans d.symm))).1
  have t : f.support = g.support := by funext x; simpa only [zero_add] using e x
  exact (h.based_draw m).trans ((congrArg (fun Z => draw Z 0) t).trans (z.based_draw n).symm)

theorem realization {η : ℝ} (p : 0 < η) (k : classified η) :
    ∀ᶠ β : ℝ in 𝓝 0, ∃! c : Curve, member η β c := by
  have e : Tendsto (fun β : ℝ => β/(2*amplitude)) (𝓝 0) (𝓝 0) := by
    have t : Continuous (fun β : ℝ => β/(2*amplitude)) := by fun_prop
    simpa only [zero_div] using t.tendsto 0
  filter_upwards [e.eventually (family p)] with β u
  obtain ⟨Z,L,h,v,g,a⟩ := u
  have w : member η β (draw Z 0) := by
    unfold member
    rw [read_draw]
    exact ⟨pure h,v,draw_based Z,L,g,by
      rw [alpha,a,mul_div_cancel₀ _ (mul_pos two_pos amplitude_pos).ne']⟩
  exact ⟨draw Z 0,w,fun _ y => unique_based k y w⟩

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real

def fraction (β : ℝ) (m : ℤ) (q : ℕ) : Prop :=
  0 < q ∧ (m:ℝ)*(2*π) = (q:ℝ)*β

def leastPeriod (F : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic F T ∧ ∀ L > 0, Function.Periodic F L → T ≤ L

def closes (c : Curve) : Prop := ∃ T > 0, Function.Periodic c.position T
variable {β s t : ℝ} {m : ℤ} {q n : ℕ} {c : Curve}

theorem fraction.denominator (h : fraction β m q) (r : Nat.Coprime q m.natAbs)
    (v : aligned (n*β)) : q ∣ n := by
  obtain ⟨k,w⟩ := v
  have eq : (m:ℝ)*n = k*q := by
    apply mul_right_cancel₀ (mul_pos two_pos pi_pos).ne'
    linear_combination (n:ℝ) * h.2 - (q:ℝ) * w
  have e : m*(n:ℤ) = k*(q:ℤ) := by exact_mod_cast eq
  have t := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at t
  exact r.dvd_of_dvd_mul_left (t.symm ▸ dvd_mul_left q k.natAbs)

theorem primitive_period (f : c.Profile 0) (p : Passage c.support s t)
    (v : fraction (alpha c.support s t) m q) (r : Nat.Coprime q m.natAbs) :
    leastPeriod c.position (q*span s t) := by
  have h := mul_pos (show 0 < (q:ℝ) by exact_mod_cast v.1) p.span_pos
  refine ⟨h,(f.period_iff p h.le).mpr ⟨q,rfl,m,v.2⟩,?_⟩
  intro L l k
  obtain ⟨n,a,w⟩ := (f.period_iff p l.le).mp k
  have i : 0 < (n:ℝ) := pos_of_mul_pos_left (a ▸ l) p.span_pos.le
  have e := Nat.le_of_dvd (show 0 < n by exact_mod_cast i) (v.denominator r w)
  rw [a]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) p.span_pos.le

theorem closed_iff_fraction (f : c.Profile 0) (p : Passage c.support s t) :
    closes c ↔ ∃ (m : ℤ) (q : ℕ), fraction (alpha c.support s t) m q := by
  constructor
  · rintro ⟨L,l,u⟩
    obtain ⟨q,k,m,v⟩ := (f.period_iff p l.le).mp u
    have i : 0 < (q:ℝ) := pos_of_mul_pos_left (k ▸ l) p.span_pos.le
    exact ⟨m,q,by exact_mod_cast i,v⟩
  · rintro ⟨m,q,d,e⟩
    have a := mul_pos (show 0 < (q:ℝ) by exact_mod_cast d) p.span_pos
    exact ⟨_,a,(f.period_iff p a.le).mpr ⟨q,rfl,m,e⟩⟩

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real

theorem ratio {β : ℝ} :
    (∃ (m : ℤ) (q : ℕ), fraction β m q) ↔ ∃ r : ℚ, β/(2*π) = r := by
  have u := (mul_pos two_pos pi_pos).ne'
  constructor
  · rintro ⟨m,q,h,v⟩
    have p : 0 < (q:ℝ) := by exact_mod_cast h
    refine ⟨(m:ℚ)/q,?_⟩
    push_cast
    rw [div_eq_div_iff u p.ne',mul_comm β,v]
  · rintro ⟨r,h⟩
    have p : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
    rw [Rat.cast_def,div_eq_div_iff u p.ne'] at h
    exact ⟨r.num,r.den,r.den_pos,by rw [←h,mul_comm]⟩

theorem closed_iff (c : Curve) (f : c.Profile 0) {s t : ℝ} (p : Passage c.support s t) :
    closes c ↔ ∃ r : ℚ, alpha c.support s t/(2*π) = r :=
  (closed_iff_fraction f p).trans ratio

theorem coprime_period {c : Curve} (f : c.Profile 0) {s t : ℝ}
    (p : Passage c.support s t) (r : ℚ) (v : alpha c.support s t/(2*π) = r) :
    leastPeriod c.position (r.den*span s t) := by
  have b : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def,div_eq_div_iff (mul_pos two_pos pi_pos).ne' b.ne'] at v
  exact primitive_period f p (m:=r.num) ⟨r.den_pos,by rw [←v,mul_comm]⟩ r.reduced.symm

theorem zero_based {η} (p : 0 < η) (k : classified η) :
    member η 0 (draw lemniscate 0) ∧ ∀ c, member η 0 c → c = draw lemniscate 0 := by
  have v : member η 0 (draw lemniscate 0) := by
    unfold member
    rw [read_draw]
    exact ⟨pure lemniscate_law,lemniscate_inside p,draw_based _,_,lemniscate_passage,
      by rw [alpha,lemniscate_opening,mul_zero]⟩
  exact ⟨v,fun _ u => unique_based k u v⟩

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real

def rotate (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (cos a*v.1 - sin a*v.2,sin a*v.1+cos a*v.2)
def reflected (a : ℝ) (v : ℝ × ℝ) := rotate (2*a) (-v.1,v.2)

def coords (Z : ℝ → Point) (s : ℝ) := (2*(Z s).2.2.2,root*(Z s).2.2.1)

theorem rotated (Z a s) : (draw Z a).position s = rotate (angle Z a s) (coords Z s) := by
  ext <;> simp [position,draw,coords,rotate] <;> ring

theorem rotate_sum (a b : ℝ) (v) : rotate (a+b) v = rotate a (rotate b v) := by
  ext <;> simp [rotate,cos_add,sin_add] <;> ring

theorem reflect_angle (a b : ℝ) (v : ℝ × ℝ) :
    reflected a (rotate b v) = rotate (2*a-b) (-v.1,v.2) := by
  ext <;> simp [reflected,rotate,cos_sub,sin_sub] <;> ring

variable {c f : Curve} {s t u v : ℝ}

theorem shifted_angle {Z Y : ℝ → Point} (h : law 0 Z) (k : law 0 Y)
    (e : ∀ x, Z (s+x) = Y (t+x)) (a b x : ℝ) :
    angle Z a (s+x) = (angle Z a s - angle Y b t) + angle Y b (t+x) := by
  have g := h.translate_open s (s+x)
  have d := k.translate_open t (t+x)
  rw [add_sub_cancel_left,show translated Z s = translated Y t from funext e] at g
  rw [add_sub_cancel_left] at d
  unfold opening at g d
  unfold angle
  linear_combination amplitude * (d - g)

theorem rotate_profiles (h : c.Profile 0) (k : f.Profile 0)
    (e : ∀ x, c.support (s+x) = f.support (t+x)) :
    ∃ a : ℝ, ∀ x, c.position (s+x) = rotate a (f.position (t+x)) := by
  obtain ⟨a,i⟩ := h.drawn
  obtain ⟨b,j⟩ := k.drawn
  refine ⟨angle c.support a s - angle f.support b t,fun x => ?_⟩
  have d := congrArg (fun C : Curve => C.position (s+x)) i
  have l := congrArg (fun C : Curve => C.position (t+x)) j
  calc
    _ = (draw c.support a).position (s+x) := d
    _ = rotate (angle c.support a s - angle f.support b t) ((draw f.support b).position (t+x)) := by
      rw [rotated,rotated,shifted_angle h.original k.original e a b x,rotate_sum]
      simp only [coords,e x]
    _ = _ := congrArg (rotate _) l.symm

theorem congruent {η : ℝ} (j : classified η) (h : c.Profile 0) (k : f.Profile 0)
    (w : inside η c.support) (d : inside η f.support) (p : Passage c.support s t)
    (q : Passage f.support u v) (e : alpha c.support s t = alpha f.support u v) :
    t-s=v-u ∧ ∃ a : ℝ, ∀ x, c.position (s+x) = rotate a (f.position (u+x)) := by
  obtain ⟨l,g⟩ := j.2 h.original w p k.original d q (opening_eq e)
  exact ⟨g,rotate_profiles h k l⟩

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real
variable {Z : ℝ → Point} {c : Curve} {s : ℝ}

theorem mirrored_angle (h : law 0 Z) (v : joint (Z s)) (a x) :
    angle Z a (2*s-x) = 2*angle Z a s - angle Z a x := by
  have d (y) : HasDerivAt (fun t => angle Z a (2*s-t) + angle Z a t) 0 y := by
    have k : law (pitch 0) Z := by rwa [pitch_zero.mpr rfl]
    apply (((dangle k a (2*s-y)).comp y ((hasDerivAt_id' y).const_sub (2*s))).add
      (dangle k a y)).congr_deriv
    simp [h.reflected v,reflectState]
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=s) (b:=x) (fun y _ => d y) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero,show 2*s-s=s by ring] at b
  linarith

/-- Reflection in the line through the normal at the joint. -/
theorem Profile.axis (h : c.Profile 0) (k : joint (c.support s)) :
    ∃ a, ∀ x, c.position (2*s-x) = reflected a (c.position x) := by
  obtain ⟨a,u⟩ := h.drawn
  refine ⟨angle c.support a s,fun x => ?_⟩
  calc
    _ = (draw c.support a).position (2*s-x) := congrArg (fun z : Curve => z.position (2*s-x)) u
    _ = reflected (angle c.support a s) ((draw c.support a).position x) := by
      rw [rotated,rotated,reflect_angle,mirrored_angle h.original k]
      simp [coords,h.original.reflected k,reflectState]
    _ = _ := congrArg (fun z : Curve => reflected _ (z.position x)) u.symm

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real

def symmetric (c : Curve) (s : ℝ) := ∃ a, ∀ x, c.position (2*s-x) = reflected a (c.position x)
def code (c : Curve) (s t : ℝ) := alpha c.support s t / (2*π)

structure Circuit (c : Curve) (s t : ℝ) : Prop where
  passage : Passage c.support s t
  first : symmetric c s
  second : symmetric c t
  period : Function.Periodic c.support (span s t)
  least : ∀ C > 0, Function.Periodic c.support C → span s t ≤ C
  close : closes c ↔ ∃ r : ℚ, code c s t = r
  primitive : ∀ r : ℚ, code c s t = r → leastPeriod c.position (r.den*span s t)

variable {c : Curve} {η b : ℝ}

theorem exhaust (z : classified η) (h : c.Profile b) (u : inside η c.support) :
    b = 0 ∧ ∃ s t, Circuit c s t := by
  obtain ⟨p,s,t,k⟩ := z.1 h.support_law u
  have e := pitch_zero.mp p
  subst b
  exact ⟨rfl,s,t,k,h.axis k.start,h.axis k.finish,k.period h.original,
    fun _ l q => k.minimal h.original l q,closed_iff c h k,fun r v => coprime_period h k r v⟩

theorem standard_zero (z : classified η) (p : 0 < η) (h : c.Profile 0)
    {s t : ℝ} (k : Passage c.support s t) (u : inside η c.support)
    (v : alpha c.support s t = 0) :
    t - s = Bernoulli.P ∧
    ∃ a : ℝ, ∀ x, c.position (s+x) = rotate a ((draw lemniscate 0).position x) := by
  have a : opening c.support s t = 0 :=
    (mul_eq_zero.mp v).resolve_left (mul_pos two_pos amplitude_pos).ne'
  obtain ⟨m,l⟩ := (z.zero_member p h.original u k).mp a
  have e : ∀ x, c.support (s+x) = (draw lemniscate 0).support (0+x) := by
    intro x
    rw [read_draw,zero_add,m]
  obtain ⟨θ,i⟩ := rotate_profiles h (pure lemniscate_law) e
  exact ⟨l,θ,fun x => by simpa only [zero_add] using i x⟩

end Curve

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Curve.Profile.coordinates
#print axioms ClosedSimilarity.HillReturn.Curve.Profile.support_law
#print axioms ClosedSimilarity.HillReturn.Curve.Profile.state_period
#print axioms ClosedSimilarity.HillReturn.Curve.draw_law
#print axioms ClosedSimilarity.HillReturn.Curve.read_draw
#print axioms ClosedSimilarity.HillReturn.Curve.Profile.drawn
#print axioms ClosedSimilarity.HillReturn.Curve.Profile.period_iff
#print axioms ClosedSimilarity.HillReturn.Curve.realization
#print axioms ClosedSimilarity.HillReturn.Curve.primitive_period
#print axioms ClosedSimilarity.HillReturn.Curve.closed_iff_fraction
#print axioms ClosedSimilarity.HillReturn.Curve.closed_iff
#print axioms ClosedSimilarity.HillReturn.Curve.coprime_period
#print axioms ClosedSimilarity.HillReturn.Curve.zero_based
#print axioms ClosedSimilarity.HillReturn.Curve.congruent
#print axioms ClosedSimilarity.HillReturn.Curve.Profile.axis
#print axioms ClosedSimilarity.HillReturn.Curve.exhaust
#print axioms ClosedSimilarity.HillReturn.Curve.standard_zero
