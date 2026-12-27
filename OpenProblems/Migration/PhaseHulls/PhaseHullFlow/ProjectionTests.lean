import LengthGrowth.LongChords.ActualRecovery

/-! # Differentiating integral tests for the weak scalar projection on a phase interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

def exactDay (a b : ℝ) (G : Set ℝ) (f g : ℝ → ℝ) :=
  ∃ h,Trace a b G f g h

theorem exactDay.sub {f₁ g₁ : ℝ → ℝ} (u : exactDay a b G f g)
    (v : exactDay a b G f₁ g₁) : exactDay a b G (fun t => f t-f₁ t) (fun t => g t-g₁ t) := by
  obtain ⟨u,i,j,k⟩ := u
  obtain ⟨v,c,d,e⟩ := v
  refine ⟨_,i.fun_sub c,fun t h => by simp only [j h,d h],?_⟩
  filter_upwards [k,e] with t h w z
  exact (h z).fun_sub (w z)

theorem clock_scale (c : Clock a b G D N) (z : 1≤L) :
    Clock a b G (fun t => L*D t) (fun t => L*N t) := by
  refine ⟨c.span,c.good,c.full,fun t => one_le_mul_of_one_le_of_one_le z (c.pos t),
    c.finite.const_mul _,?_⟩
  funext t;rw [c.primitive,intervalIntegral.integral_const_mul]

theorem linear_support (c : Clock a b G D N) (p : 0<P) (z : Time.Path P a b G N X V)
    (i : 1≤L) (e : ∀ s∈G,∃ q : ℝ → ℝ,Sq P q ∧ normSq P q≤L*D s ∧
      pair P q (V s)=g s ∧ ∀ t∈G,pair P q (X t)-pair P q (X s)≤f t-f s) :
    exactDay a b G f g := by
  apply (clock_scale c i).chain
  constructor
  intro s u
  obtain ⟨w,y,l,r,m⟩ := e s u
  refine ⟨fun t => pair P w (X t)-pair P w (X s),
    (z.observation c p y).sub continuousOn_const,sub_self _,?_,?_⟩
  · rw [←r];exact (z.weak s u w y).sub_const _
  intro t v
  refine ⟨m t v,?_⟩
  have q := z.diff p y (Ioo_subset_Icc_self (c.good u)) (Ioo_subset_Icc_self (c.good v))
  rw [←mul_sub,abs_mul,abs_of_pos (zero_lt_one.trans_le i)]
  linarith only [q,abs_nonneg (pair P w (X t)-pair P w (X s)),
    mul_le_mul_of_nonneg_left l (abs_nonneg (t-s)),
    le_mul_of_one_le_left (abs_nonneg (N t-N s)) i]

theorem difference_support {f₁ g₁ : ℝ → ℝ} (c : Clock a b G D N)
    (p : 0<P) (z : Time.Path P a b G N X V) (i : 1≤L)
    (e : ∀ s∈G,∃ q : ℝ → ℝ,Sq P q ∧ normSq P q≤L*D s ∧
      pair P q (V s)=g s+g₁ s ∧ ∀ t∈G,pair P q (X t)-pair P q (X s)≤
        (f t+f₁ t)-(f s+f₁ s)) (j : exactDay a b G f₁ g₁) :
    exactDay a b G f g := by
  have w := linear_support (f:=fun t => f t+f₁ t) (g:=fun t => g t+g₁ t) c p z i e
  simpa using w.sub j

end

/-! ## Quadratic tests on a phase period -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

theorem norm_nonneg (p : 0<P) (f : ℝ → ℝ) : 0≤normSq P f :=
  intervalIntegral.integral_nonneg p.le fun _ _ => sq_nonneg _

theorem sq_mul (c : ℝ) (h : Sq P f) : Sq P (fun x => c*f x) := by
  refine ⟨h.1.const_mul _,?_⟩
  simp_rw [mul_pow];exact h.2.const_mul _

theorem sq_sum (h : Sq P f) (k : Sq P g) : Sq P (fun x => f x+g x) := by
  refine ⟨h.1.add k.1,?_⟩
  simp_rw [add_sq, mul_assoc]
  exact (h.2.add ((h.prod k).const_mul _)).add k.2

theorem sq_diff (h : Sq P f) (k : Sq P g) : Sq P (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using sq_sum h (sq_mul (-1) k)

theorem norm_mul (c P : ℝ) (f : ℝ → ℝ) :
    normSq P (fun s => c*f s)=c^2*normSq P f := by
  simp only [normSq,mul_pow,intervalIntegral.integral_const_mul]

theorem norm_sum (p : 0<P) (h : Sq P f) (k : Sq P g) :
    normSq P (fun x => f x+g x)≤2*normSq P f+2*normSq P g := by
  unfold normSq
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (h.2.const_mul _) (k.2.const_mul _)]
  refine intervalIntegral.integral_mono_on p.le (sq_sum h k).2
    ((h.2.const_mul _).add (k.2.const_mul _)) ?_
  intro x _;linarith only [sq_nonneg (f x-g x)]

theorem norm_diff (p : 0<P) (h : Sq P f) (k : Sq P g) :
    normSq P (fun x => f x-g x)≤2*normSq P f+2*normSq P g := by
  have y := norm_sum p h (sq_mul (-1) k)
  rw [norm_mul] at y
  norm_num [sub_eq_add_neg] at y
  exact y

theorem pair_sum (h : Sq P f) (k : Sq P g) (l : Sq P q) :
    pair P (fun x => f x+g x) q=pair P f q+pair P g q := by
  simp only [pair,add_mul,intervalIntegral.integral_add (h.prod l) (k.prod l)]

theorem pair_sub (h : Sq P f) (k : Sq P g) (l : Sq P q) :
    pair P (fun x => f x-g x) q=pair P f q-pair P g q := by
  simp only [pair,sub_mul,intervalIntegral.integral_sub (h.prod l) (k.prod l)]

theorem pair_mul (P c : ℝ) (f g : ℝ → ℝ) :
    pair P (fun x => c*f x) g=c*pair P f g := by
  simp only [pair,mul_assoc,intervalIntegral.integral_const_mul]

theorem pair_diag (P : ℝ) (f : ℝ → ℝ) : pair P f f=normSq P f := by
  simp only [pair,normSq,sq]

end

/-! ## The quadratic comparison functional for a scalar projection -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

/-- A scalar projection, its spatial derivative and its physical velocity. -/
structure Strip (P a b M : ℝ) (G : Set ℝ) (D N : ℝ → ℝ) (X U V : ℝ → ℝ → ℝ) : Prop where
  pos : 0<P
  cap : 1≤M
  clock : Clock a b G D N
  path : Time.Path P a b G N X V
  slope : ∀ t∈G,∀ᵐ x,x∈uIoc 0 P → deriv (X t) x=U t x
  ac : ∀ t∈G,AbsolutelyContinuousOnInterval (U t) 0 P
  loop : ∀ t∈G,U t P=U t 0
  control : ∀ t∈G,Sq P (deriv (U t)) ∧ normSq P (deriv (U t))≤M*D t
  size : ∀ t∈G,normSq P (X t)≤M*D t

def penal (P C : ℝ) (X U : ℝ → ℝ → ℝ) (t : ℝ) :=
  C*(normSq P (X t)+normSq P (U t))

def response (C : ℝ) (X U : ℝ → ℝ → ℝ) (t x : ℝ) :=
  (2*C)*(X t x-deriv (U t) x)

def loss (P : ℝ) (X U : ℝ → ℝ → ℝ) (s t : ℝ) := gap P (X s) (X t)+gap P (U s) (U t)

namespace Strip
variable (i : Strip P a b M G D N X U V)
include i

theorem xac (j : t∈G) : AbsolutelyContinuousOnInterval (X t) 0 P :=
  i.path.spatial _ (Ioo_subset_Icc_self (i.clock.good j))

theorem fx (j : t∈G) : Sq P (X t) := Sq.of_cont (i.xac j).continuousOn
theorem fu (j : t∈G) : Sq P (U t) := Sq.of_cont (i.ac t j).continuousOn

theorem bound (j : t∈G) (C : ℝ) :
    Sq P (response C X U t) ∧ normSq P (response C X U t) ≤ ((2*C)^2*(4*M))*D t := by
  obtain ⟨y,r⟩ := i.control t j
  refine ⟨sq_mul _ (sq_diff (i.fx j) y),?_⟩
  unfold response
  rw [norm_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [norm_diff i.pos (i.fx j) y,i.size t j,r]

theorem gradient (j : s∈G) (k : t∈G) (C : ℝ) :
    pair P (response C X U s) (X t)-pair P (response C X U s) (X s)=
      penal P C X U t-penal P C X U s-C*loss P X U s t := by
  have e (t) (l : t∈G) : pair P (response C X U s) (X t)=
      2*C*(pair P (X s) (X t)+pair P (U s) (U t)) := by
    unfold response
    rw [pair_mul,pair_sub (i.fx j) (i.control s j).1 (i.fx l),
      parts (i.ac _ j) (i.loop _ j) (i.xac l) (i.path.loop _ l) (i.slope _ l),sub_neg_eq_add]
  rw [e t k,e s j,pair_diag,pair_diag,loss,gap_id (i.fx j) (i.fx k),
    gap_id (i.fu j) (i.fu k)]
  unfold penal
  ring

theorem penalty (c : 0≤C) :
    exactDay a b G (penal P C X U) (fun t => pair P (response C X U t) (V t)) := by
  have p := zero_lt_one.trans_le i.cap
  refine linear_support i.clock i.pos i.path (show 1≤(2*C)^2*(4*M)+1 by
    exact le_add_of_nonneg_left (by positivity)) ?_
  intro s j
  have h := zero_lt_one.trans_le (i.clock.pos s)
  obtain ⟨z,w⟩ := i.bound j C
  refine ⟨_,z,w.trans (by gcongr;linarith),rfl,?_⟩
  intro t k
  rw [i.gradient j k]
  exact sub_le_self _ (mul_nonneg c (add_nonneg (norm_nonneg i.pos _) (norm_nonneg i.pos _)))

end Strip

end

/-! ## Time differentiation by adding and subtracting the quadratic functional -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Strip
variable (i : Strip P a b M G D N X U V)
include i

theorem derivative (c : 0≤C) (h : 0≤K)
    (w : ∀ s∈G,∃ q : ℝ → ℝ,Sq P q ∧ normSq P q≤K*D s ∧ pair P q (V s)=g s ∧
      ∀ t∈G,pair P q (X t)-pair P q (X s)≤f t-f s+C*loss P X U s t) :
    exactDay a b G f g := by
  have p := zero_lt_one.trans_le i.cap
  have l : 1≤2*K+2*((2*C)^2*(4*M))+1 := le_add_of_nonneg_left (by positivity)
  refine difference_support i.clock i.pos i.path l ?_ (i.penalty c)
  intro s j
  obtain ⟨q,k,r,d,u⟩ := w s j
  obtain ⟨a,z⟩ := i.bound j C
  have n := zero_lt_one.trans_le (i.clock.pos s)
  refine ⟨_,sq_sum k a,?_,?_,?_⟩
  · linarith only [norm_sum i.pos k a,r,z,n]
  · rw [pair_sum k a (i.path.speed _ j),d]
  intro t e
  rw [pair_sum k a (i.fx e),pair_sum k a (i.fx j)]
  linarith only [i.gradient j e C,u t e]

end Strip

end

/-! ## First variation for a function of the projection and its spatial derivative -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

theorem integral_support {F R S T : ℝ → ℝ} (p : 0<P)
    (i : Sq P f) (j : Sq P g) (k : Sq P l) (m : Sq P q)
    (r : Sq P R) (w : Sq P S) (a : IntervalIntegrable F volume 0 P)
    (b : IntervalIntegrable T volume 0 P)
    (u : ∀ x∈Icc 0 P,R x*(g x-f x)+S x*(q x-l x)≤
      T x-F x+C*((f x-g x)^2+(l x-q x)^2)) :
    pair P R g-pair P R f+(pair P S q-pair P S l)≤
      (∫ x in 0..P,T x)-(∫ x in 0..P,F x)+C*(gap P f g+gap P l q) := by
  rw [pair_change r j i,pair_change w m k]
  have L := (sq_diff i j).2
  have B := (sq_diff k m).2
  unfold pair gap normSq
  rw [←intervalIntegral.integral_add (r.prod (sq_diff j i)) (w.prod (sq_diff m k)),
    ←intervalIntegral.integral_sub b a,←intervalIntegral.integral_add L B,
    ←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (b.sub a) ((L.add B).const_mul C)]
  exact intervalIntegral.integral_mono_on p.le
    ((r.prod (sq_diff j i)).add (w.prod (sq_diff m k)))
    ((b.sub a).add ((L.add B).const_mul C)) u

def over (P : ℝ) (X : ℝ → ℝ → ℝ) (s : ℝ) := ∫ x in 0..P,X s x

namespace Strip
variable (i : Strip P a b M G D N X U V)
include i

theorem chain {F R S : ℝ → ℝ → ℝ} (c : 0≤C) (h : 0≤K)
    (e : ∀ s∈G,IntervalIntegrable (F s) volume 0 P)
    (r : ∀ s∈G,Sq P (R s))
    (w : ∀ s∈G,AC2 P (S s) ∧ S s P=S s 0)
    (l : ∀ s∈G,normSq P (fun x => R s x-deriv (S s) x)≤K*D s)
    (m : ∀ s∈G,∀ t∈G,∀ x∈Icc 0 P,R s x*(X t x-X s x)+S s x*(U t x-U s x)≤
      F t x-F s x+C*((X s x-X t x)^2+(U s x-U t x)^2)) :
    exactDay a b G (over P F) (fun s => pair P (fun x => R s x-deriv (S s) x) (V s)) := by
  apply i.derivative c h
  intro s j
  obtain ⟨q,y⟩ := w s j
  refine ⟨_,sq_diff (r s j) q.sq,l s j,rfl,?_⟩
  intro t v
  rw [pair_sub (r s j) q.sq (i.fx v),pair_sub (r s j) q.sq (i.fx j),
      parts q.1 y (i.xac v) (i.path.loop _ v) (i.slope _ v),
      parts q.1 y (i.xac j) (i.path.loop _ j) (i.slope _ j)]
  have z := integral_support i.pos (i.fx j) (i.fx v) (i.fu j) (i.fu v) (r s j)
    (Sq.of_cont q.1.continuousOn) (e _ j) (e _ v) (m s j t v)
  unfold over loss
  linarith only [z]

end Strip

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.linear_support
#print axioms MigrationGeometry.PhaseHulls.Strip.gradient
#print axioms MigrationGeometry.PhaseHulls.Strip.penalty
#print axioms MigrationGeometry.PhaseHulls.Strip.derivative
#print axioms MigrationGeometry.PhaseHulls.Strip.chain
