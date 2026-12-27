import PhaseHullFlow.VariationRule

/-! # The weak support principle for scalar projections -/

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

/-- In increasing physical time the projection has the negative diffusion sign.
The coefficient field is used in factored form to avoid differentiating it twice. -/
structure Law (P a b M β c : ℝ) (G : Set ℝ) (D N : ℝ → ℝ)
    (X U V W : ℝ → ℝ → ℝ) : Prop extends Strip P a b M G D N X U V where
  constant : 0<β
  lower : 0<c
  bounded : ∀ t∈G,∀ x∈Icc 0 P,|X t x|≤M
  active : ∀ t∈G,∃ x∈Icc 0 P,U t x≠0
  speed : ∀ t∈G,normSq P (V t)≤M*D t
  elliptic : ∀ t∈G,∀ x∈Icc 0 P,c≤W t x
  coefficient : ∀ t∈G,AC2 P (W t) ∧ W t P=W t 0 ∧ normSq P (deriv (W t))≤M*D t
  equation : ∀ t∈G,∀ᵐ x,x∈uIoc 0 P → V t x=
    -β*W t x*(W t x*deriv (U t) x+deriv (W t) x*U t x)

theorem product_square {z : ℝ} (r : 0<β) (a : 0≤x) (b : w=-β*z*(z*v+d*u)) :
    -(β*x*u^2*d^2) ≤ -(x*v)*w := by
  rw [b]
  nlinarith only [mul_nonneg (mul_nonneg r.le a) (sq_nonneg (z*v+d*u/2)),
    mul_nonneg (mul_nonneg r.le a) (sq_nonneg (d*u))]

theorem regularized_rate {z : ℝ} (r : 0<β) (h : 0<ε) (i : |x|≤M)
    (b : w=-β*z*(z*v+d*u)) (k : ℝ) :
    -ε*((M+|k|)*(1+w^2)+β*(M+|k|)^2*d^2)≤evaluated ε k x u v*w := by
  obtain ⟨a,g,l,_⟩ := test_bounds h i k u
  have A := product_square r l b
  have p := (curv_bounds h u).2.2.1
  have t : 0≤curv ε u := (curv_bounds h u).1
  have H := mul_le_mul (weight_bound (k:=k) i) p (mul_nonneg (sq_nonneg _) t) (sq_nonneg _)
  have s := mul_le_mul_of_nonneg_left H (mul_nonneg r.le (sq_nonneg d))
  have G := mul_le_mul_of_nonneg_right g (show 0≤1+w^2 by positivity)
  have F := mul_nonneg a (sq_nonneg (w+1))
  unfold evaluated
  linarith only [A,s,G,F]

end

/-! ## Integrating lower differential bounds on the set of regular times -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

def rateCap (P M k β : ℝ) := (M+|k|)*(P+M)+β*(M+|k|)^2*M

theorem exactDay.budget (y : Clock a b G D N) (H : exactDay a b G f g)
    (e : ∀ t∈G,L-K*D t≤g t) (j : s∈G) (l : t∈G) (r : s≤t) :
    (t-s)*L-K*(N t-N s)≤f t-f s := by
  obtain ⟨w,h,p,b₁⟩ := H
  have u := Ioo_subset_Icc_self (y.good j)
  have v := Ioo_subset_Icc_self (y.good l)
  have B : uIcc s t⊆uIcc a b := by
    rw [uIcc_of_le y.span.le]
    exact uIcc_subset_Icc u v
  have q := h.mono B
  have d := (y.interval u v).const_mul K
  have m : (∫ x in s..t,L-K*D x)≤∫ x in s..t,deriv w x := by
    rw [intervalIntegral.integral_of_le r,intervalIntegral.integral_of_le r]
    apply integral_mono_ae (intervalIntegrable_const.sub d).1 q.intervalIntegrable_deriv.1
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [b₁,y.full] with x k o j'
    have g' := Icc_subset_Ioo (y.good j).1 (y.good l).2 (Ioc_subset_Icc_self j')
    rw [(k g').deriv]
    exact e _ (o g')
  rw [intervalIntegral.integral_sub intervalIntegrable_const d,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,q.integral_deriv_eq_sub,p l,p j,←y.inc s u t v] at m
  exact m

end

/-! ## An integrated error proportional to the smoothing scale -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem rate_bound (h : 0<ε) (k : ℝ) (j : t∈G) :
    0-ε*rateCap P M k β*D t≤pair P (test ε k (X t) (U t)) (V t) := by
  obtain ⟨a,_,l⟩ := i.coefficient _ j
  have d := (i.path.speed _ j).2
  have z := a.2.const_mul (β*(M+|k|)^2)
  have r := (intervalIntegrable_const (c:=(1:ℝ))).add d
  have u := (r.const_mul (M+|k|)).add z
  have v := (test_energy i.pos (i.clock.pos _) h (i.toStrip.xac j) (i.ac _ j)
    (i.slope _ j) (i.control _ j).1 (i.control _ j).2 (i.bounded _ j) k).1
  have b : ∀ᵐ x,x∈uIoc 0 P → -ε*((M+|k|)*(1+V t x^2)+β*(M+|k|)^2*deriv (W t) x^2)≤
      test ε k (X t) (U t) x*V t x := by
    filter_upwards [i.equation t j,formula (k:=k) h (i.toStrip.xac j)
      (i.ac t j) (i.slope t j)] with x p w y
    rw [w y]
    exact regularized_rate i.constant h
      (i.bounded t j x (Ioc_subset_Icc_self ((uIoc_of_le i.pos.le) ▸ y))) (p y) k
  refine le_trans ?_ (compare i.pos (u.const_mul (-ε)) (v.prod (i.path.speed _ j)) b)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (r.const_mul _) z,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const d,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,intervalIntegral.integral_const_mul]
  have p := i.pos
  have m := i.constant
  have t' := zero_lt_one.trans_le i.cap
  have D' := i.clock.pos t
  have S : P+normSq P (V t)≤(P+M)*D t :=
    by linarith only [i.speed t j,le_mul_of_one_le_right p.le D']
  have x := mul_le_mul_of_nonneg_left S (show 0≤ε*(M+|k|) by positivity)
  have y := mul_le_mul_of_nonneg_left l (show 0≤ε*(β*(M+|k|)^2) by positivity)
  unfold rateCap
  unfold normSq at x y
  linarith only [x,y]

end Law

end

/-! ## Vanishing of the weighted variation before a support time -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem weighted_zero (j : s∈G) (l : t∈G) (r : s≤t)
    (e : ∀ x∈Icc 0 P,X t x≤k) :
    (∫ x in 0..P,weight k (X s x)*|U s x|)=0 := by
  have a := i.toStrip.xac j
  have b := i.ac s j
  have A := ((ac_pow (ramp_ac k a) 2).continuousOn.mul b.continuousOn.abs).intervalIntegrable
    (μ:=volume)
  apply le_antisymm _ (intervalIntegral.integral_nonneg i.pos.le
    (fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)))
  have z : Tendsto (fun ε => ε*rateCap P M k β*(N t-N s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const
      (rateCap P M k β)).mul_const (N t-N s)
  apply ge_of_tendsto z
  filter_upwards [self_mem_nhdsWithin] with ε h
  have p : 0<ε := h
  have m := variation_derivative i.toStrip i.bounded p k
  have n := m.budget i.clock (fun _ => i.rate_bound p k) j l r
  have y : variation P ε k X U t=0 := by
    unfold variation over
    apply Eq.trans (b:=∫ _ in (0:ℝ)..P,(0:ℝ)) _ (by simp)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le i.pos.le]
    intro x q
    simp [surface,weight,ramp_zero (e x q)]
  apply le_trans (b:=variation P ε k X U s)
  · exact intervalIntegral.integral_mono_on i.pos.le A
      (test_ac p a b k).1.continuousOn.intervalIntegrable
      (fun x _ => mul_le_mul_of_nonneg_left (round_min ε (U s x)).1 (sq_nonneg _))
  linarith only [n,y]
end Law

end

/-! ## The weak support principle -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem weak (j : s∈G) (l : t∈G) (r : s≤t)
    (e : ∀ x∈Icc 0 P,X t x≤k) : ∀ x∈Icc 0 P,X s x≤k := by
  have a := i.toStrip.xac j
  have b := i.ac s j
  have w : AbsolutelyContinuousOnInterval (fun x => weight k (X s x)) 0 P :=
    ac_pow (ramp_ac k a) 2
  have A := w.continuousOn.mul b.continuousOn.abs
  have Z := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)))
    A.intervalIntegrable).mp (i.weighted_zero j l r e)
  rw [Ioc_eq_empty_of_le i.pos.le,union_empty,restrict_Ioc_eq_restrict_Icc] at Z
  rw [uIcc_of_le i.pos.le] at A
  have Q := Measure.eqOn_Icc_of_ae_eq volume i.pos.ne Z A continuousOn_const
  have m (x) (h : x∈Icc 0 P) (z : U s x≠0) : ramp k (X s x)=0 := by
    have h' : ramp k (X s x)^2*|U s x|=0 := Q h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_right (abs_ne_zero.mpr z))
  obtain ⟨y,u,v⟩ := i.active _ j
  intro x h
  have H : uIcc y x⊆uIcc 0 P := by
    rw [uIcc_of_le i.pos.le];exact uIcc_subset_Icc u h
  have J : (∫ z in y..x,deriv (fun z => weight k (X s z)) z)=(∫ _ in y..x,(0:ℝ)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [a.ae_differentiableAt,i.slope s j] with z d p q
    have B := uIoc_subset_uIoc_of_uIcc_subset_uIcc H q
    have R : z∈Icc 0 P := by simpa [uIcc_of_le i.pos.le] using uIoc_subset_uIcc B
    have f : HasDerivAt (fun z => weight k (X s z)) (co k (X s z)*deriv (X s) z) z :=
      (weight_slope _ _).comp _ (d (uIoc_subset_uIcc B)).hasDerivAt
    rw [f.deriv,p B]
    by_cases d' : U s z=0
    · rw [d',mul_zero]
    rw [co,m _ R d',mul_zero,zero_mul]
  rw [(w.mono H).integral_deriv_eq_sub] at J
  simp only [weight,m y u v,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
    intervalIntegral.integral_zero] at J
  exact sub_nonpos.mp (le_trans (le_max_left _ (0:ℝ)) (sq_eq_zero_iff.mp J).le)
end Law

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.regularized_rate
#print axioms MigrationGeometry.PhaseHulls.exactDay.budget
#print axioms MigrationGeometry.PhaseHulls.Law.rate_bound
#print axioms MigrationGeometry.PhaseHulls.Law.weighted_zero
#print axioms MigrationGeometry.PhaseHulls.Law.weak
