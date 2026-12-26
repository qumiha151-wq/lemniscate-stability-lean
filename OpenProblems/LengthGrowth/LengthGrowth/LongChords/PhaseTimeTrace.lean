import LengthGrowth.LongChords.PhaseCoercivity

/-! # A chain rule on the set of regular times -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}

/-- An integrable majorant on the physical time interval. Only the dense set
of regular slices carries a spatial equation. -/
structure Clock (a b : ℝ) (G : Set ℝ) (D N : ℝ → ℝ) : Prop where
  span : a<b
  good : G ⊆ Ioo a b
  full : ∀ᵐ t, t∈Ioo a b → t∈G
  pos : ∀ t, 1≤D t
  finite : IntervalIntegrable D volume a b
  primitive : N = fun t => ∫ u in a..t,D u

variable (w : Clock a b G D N)
include w

theorem Clock.interval (i : s∈Icc a b) (j : t∈Icc a b) :
    IntervalIntegrable D volume s t := by
  apply w.finite.mono_set
  rw [uIcc_of_le w.span.le]
  exact uIcc_subset_Icc i j

theorem Clock.inc (s) (i : s∈Icc a b) (t) (j : t∈Icc a b) : N t-N s=∫ u in s..t,D u := by
  have v : a∈Icc a b := left_mem_Icc.mpr w.span.le
  rw [w.primitive]
  exact intervalIntegral.integral_interval_sub_left (w.interval v j) (w.interval v i)

theorem Clock.mon : MonotoneOn N (Icc a b) := by
  intro s i t j h
  rw [←sub_nonneg,w.inc s i t j]
  exact intervalIntegral.integral_nonneg h (fun v _ => zero_le_one.trans (w.pos v))

theorem Clock.ac : AbsolutelyContinuousOnInterval N a b := by
  rw [w.primitive]
  exact w.finite.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

theorem Clock.pick (i : x∈Ioo a b) (j : y∈Ioo a b) (h : x<y) :
    ∃ s∈G,s∈Icc x y ∧ (y-x)*D s≤2*(N y-N x) := by
  have t := w.interval (Ioo_subset_Icc_self i) (Ioo_subset_Icc_self j)
  have e := w.inc x (Ioo_subset_Icc_self i) y (Ioo_subset_Icc_self j)
  have v := intervalIntegral.integral_mono_on h.le (intervalIntegrable_const (c:=(1:ℝ))) t
    (fun s _ => w.pos s)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,←e] at v
  by_contra! z
  have o : (∫ _ in x..y, 2*(N y-N x)/(y-x))≤∫ u in x..y,D u := by
    apply intervalIntegral.integral_mono_ae_restrict h.le intervalIntegrable_const t
    filter_upwards [ae_restrict_of_ae w.full,ae_restrict_mem measurableSet_Icc] with s g p
    have n := z s (g ⟨i.1.trans_le p.1,p.2.trans_lt j.2⟩) p
    exact (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith only [n])
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_div_cancel₀ _ (sub_pos.mpr h).ne',←e] at o
  linarith only [h,v,o]

end Time
end Phase

end

/-! ## A partition proof of absolute continuity at the regular times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}

def Steps (G : Set ℝ) (D N f : ℝ → ℝ) :=
  ∀ s∈G,∀ t∈G,s≤t →
    |f t-f s|≤(t-s)*(D s+D t)+(N t-N s)

variable (w : Clock a b G D N)
include w

theorem Clock.mesh (e : Steps G D N f) (hp : 0<h)
    (i : s∈G) (j : t∈G) (l : s≤x) (m : x≤s+h) (r : x≤t)
    (n : ℕ) (z : t≤x+n*h) :
    |f t-f s|≤2*h*(D s+D t)+(N t-N s)+8*(N t-N x) := by
  induction n generalizing s x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at z
    have y := le_antisymm z r
    subst t
    have o := e s i x j l
    have g : 0≤D s+D x := by linarith only [w.pos s,w.pos x]
    linarith only [o,mul_le_mul_of_nonneg_right (show x-s≤2*h by linarith only [m,hp]) g]
  | succ n ih =>
    have ix : x∈Ioo a b := ⟨(w.good i).1.trans_le l,r.trans_lt (w.good j).2⟩
    have o := e s i t j (l.trans r)
    have g (u v) : 0≤D u+D v := by linarith only [w.pos u,w.pos v]
    rcases le_or_gt t (x+h) with v|v
    · have k := w.mon (Ioo_subset_Icc_self ix) (Ioo_subset_Icc_self (w.good j)) r
      linarith only [k,o,mul_le_mul_of_nonneg_right
        (show t-s≤2*h by linarith only [m,v]) (g s t)]
    have y : x+h∈Ioo a b :=
      ⟨ix.1.trans (lt_add_of_pos_right _ hp),v.trans (w.good j).2⟩
    obtain ⟨u,b,⟨u₁,u₂⟩,c⟩ := w.pick ix y (lt_add_of_pos_right _ hp)
    have k := ih b u₂ (add_le_add_left u₁ h) v.le (by push_cast at z;linarith only [z])
    have a := (e s i u b (l.trans u₁)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right
        (show u-s≤2*h by linarith only [m,u₂]) (g s u)) _)
    linarith only [a,k,abs_sub_le (f t) (f u) (f s),c]

theorem Clock.bound (e : Steps G D N f) (i : s∈G) (j : t∈G) (l : s≤t) :
    |f t-f s|≤9*(N t-N s) := by
  have m : Tendsto (fun h : ℝ => 2*h*(D s+D t)+9*(N t-N s)) (𝓝[>] 0)
      (𝓝 (9*(N t-N s))) := by
    have c : Continuous (fun h : ℝ => 2*h*(D s+D t)+9*(N t-N s)) := by fun_prop
    simpa only [mul_zero,zero_mul,zero_add] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply ge_of_tendsto m
  filter_upwards [self_mem_nhdsWithin] with h p
  have hp : 0<h := p
  obtain ⟨n,y⟩ := exists_nat_ge ((t-s)/h)
  have a := w.mesh e hp i j (le_refl s) (le_add_of_nonneg_right hp.le) l n
    (by linarith only [(div_le_iff₀ hp).mp y])
  linarith only [a]

end Time
end Phase

end

/-! ## Absolutely continuous representatives on the full interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}

theorem ac_of_control (h : AbsolutelyContinuousOnInterval g a b)
    (m : ∀ s t,dist (f s) (f t)≤9*dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval f a b := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε e
  obtain ⟨δ,d,l⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp h (ε/9) (by positivity)
  refine ⟨δ,d,fun E i p => ?_⟩
  have j := l E i p
  apply lt_of_le_of_lt (Finset.sum_le_sum (s:=Finset.range E.1)
    (fun k _ => m (E.2 k).1 (E.2 k).2))
  rw [←Finset.mul_sum]
  linarith only [j]

variable (w : Clock a b G D N)
include w

theorem Clock.dense : Icc a b ⊆ closure G := by
  rw [←closure_Ioo w.span.ne]
  apply closure_minimal _ isClosed_closure
  intro s i
  apply Metric.mem_closure_iff.mpr
  intro ε e
  obtain ⟨x,n,l⟩ := exists_between (lt_min i.2 (lt_add_of_pos_right s e))
  obtain ⟨t,j,k,_⟩ := w.pick i ⟨i.1.trans n,l.trans_le (min_le_left _ _)⟩ n
  refine ⟨t,j,?_⟩
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr k.1)]
  linarith only [k.2,l.trans_le (min_le_right _ _)]

theorem Clock.rise : StrictMonoOn N G := by
  intro s i t j h
  have p := Ioo_subset_Icc_self (w.good i)
  have q := Ioo_subset_Icc_self (w.good j)
  have e := intervalIntegral.integral_mono_on h.le (intervalIntegrable_const (c:=(1:ℝ)))
    (w.interval p q) (fun t _ => w.pos _)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,←w.inc s p t q] at e
  linarith only [e,h]

theorem Clock.extend (e : Steps G D N f) :
    ∃ v,AbsolutelyContinuousOnInterval v a b ∧ EqOn v f G := by
  let F x := f (Function.invFunOn N G x)
  have j (s) (i : s∈G) : F (N s)=f s :=
    congrArg f (w.rise.injOn.leftInvOn_invFunOn i)
  have h : LipschitzOnWith 9 F (N '' G) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,i,rfl⟩ _ ⟨t,k,rfl⟩
    rw [j s i,j t k,Real.dist_eq,Real.dist_eq]
    change _≤(9:ℝ)* |N s-N t|
    rcases le_total s t with v|v
    · rw [abs_sub_comm (f s),abs_sub_comm (N s),
        abs_of_nonneg (sub_nonneg.mpr (w.rise.monotoneOn i k v))]
      exact w.bound e i k v
    rw [abs_of_nonneg (sub_nonneg.mpr (w.rise.monotoneOn k i v))]
    exact w.bound e k i v
  obtain ⟨g,l,m⟩ := h.extend_real
  exact ⟨fun s => g (N s),ac_of_control w.ac (fun s t => l.dist_le_mul (N s) (N t)),
    fun _ i => (m (mem_image_of_mem N i)).symm.trans (j _ i)⟩

end Time
end Phase

end

/-! ## A chain rule from affine lower supports at regular slices -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}

def Trace (a b : ℝ) (G : Set ℝ) (f g h : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval h a b ∧ EqOn h f G ∧
  ∀ᵐ t,t∈Ioo a b → HasDerivAt h (g t) t

structure Supports (a b : ℝ) (G : Set ℝ) (D N f g : ℝ → ℝ) : Prop where
  test : ∀ s∈G,∃ v : ℝ → ℝ,ContinuousOn v (Icc a b) ∧ v s=0 ∧
    HasDerivAt v (g s) s ∧ ∀ t∈G,
    v t≤f t-f s ∧ |v t|≤|t-s| *D s+ |N t-N s|

variable (w : Clock a b G D N)
include w

theorem Clock.chain (e : Supports a b G D N f g) : ∃ h,Trace a b G f g h := by
  have z : Steps G D N f := by
    intro s i t j l
    obtain ⟨u,_,_,_,m⟩ := e.test s i
    obtain ⟨v,_,_,_,n⟩ := e.test t j
    obtain ⟨m₁,m₂⟩ := m t j
    obtain ⟨n₁,n₂⟩ := n s i
    rw [abs_of_nonneg (sub_nonneg.mpr l),
      abs_of_nonneg (sub_nonneg.mpr (w.rise.monotoneOn i j l))] at m₂
    rw [abs_sub_comm s,abs_sub_comm (N s),abs_of_nonneg (sub_nonneg.mpr l),
      abs_of_nonneg (sub_nonneg.mpr (w.rise.monotoneOn i j l))] at n₂
    have r (x) := mul_nonneg (sub_nonneg.mpr l) (zero_le_one.trans (w.pos x))
    rw [abs_le]
    exact ⟨by linarith only [m₁,m₂,neg_le_abs (u t),r t],
      by linarith only [n₁,n₂,neg_le_abs (v s),r s]⟩
  obtain ⟨h,c,m⟩ := w.extend z
  refine ⟨h,c,m,?_⟩
  filter_upwards [w.full,c.ae_differentiableAt] with s i d n
  have l := i n
  obtain ⟨v,k,r,dv,j⟩ := e.test s l
  have y : ContinuousOn h (Icc a b) := by
    simpa only [uIcc_of_le w.span.le] using c.continuousOn
  have p : G ⊆ {t | t∈Icc a b ∧ v t≤h t-h s} := by
    intro t q
    refine ⟨Ioo_subset_Icc_self (w.good q),?_⟩
    rw [m q,m l]
    exact (j t q).1
  have u : Icc a b ⊆ {t | t∈Icc a b ∧ v t≤h t-h s} :=
    w.dense.trans (closure_minimal p (isClosed_Icc.isClosed_le k (y.sub continuousOn_const)))
  have k₀ : IsLocalMin (fun t => h t-v t) s := by
    filter_upwards [Icc_mem_nhds n.1 n.2] with t t₀
    change h s-v s≤h t-v t
    linarith only [(u t₀).2,r]
  have dh := (d (by rw [uIcc_of_le w.span.le];exact Ioo_subset_Icc_self n)).hasDerivAt
  exact dh.congr_deriv (sub_eq_zero.mp (k₀.hasDerivAt_eq_zero (dh.fun_sub dv)))

end Time
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Time.Clock.pick
#print axioms LengthGrowth.LongChords.Phase.Time.Clock.bound
#print axioms LengthGrowth.LongChords.Phase.Time.Clock.extend
#print axioms LengthGrowth.LongChords.Phase.Time.Clock.chain
