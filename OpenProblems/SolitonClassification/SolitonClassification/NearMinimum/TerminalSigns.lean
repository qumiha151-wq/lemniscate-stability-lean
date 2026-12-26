import SolitonClassification.NearMinimum.PhaseComparison

/-! # Long-window sign transfer and cancellation of two matching conditions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace PhaseOrder
variable {k b d t : ℕ → ℝ} {M N P : ℕ → ℝ → ℝ} {c C H D ε x a : ℝ} {φ : ℕ → ℕ}

def Pulse (P : ℝ → ℝ) (a b c : ℝ) :=
  ∃ Z : ℝ → ℝ, c≤Z b-Z a ∧ ∀ t∈Icc a b, ∃ x, HasDerivAt Z x t ∧ x≤P t

/-- In a run the large initial time is chosen first, independently of
the index. The pointwise starting variations vanish at each such time. -/
structure Run (k b : ℕ → ℝ) (M N : ℕ → ℝ → ℝ) (D : ℝ) : Prop where
  long : Tendsto b atTop atTop
  data : ∃ C H c, 0<c ∧ ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 D) ∧
    ∃ P : ℕ → ℝ → ℝ, ∀ᶠ a in atTop,
      Tendsto (fun n => M n a) atTop (𝓝 0) ∧ Tendsto (fun n => N n a) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Law (k n) a (b n) C (d n) (P n) (M n) (N n) ∧ k n*b n≤H ∧
        Pulse (P n) a (b n) c

theorem cheap (C H : ℝ) (h : 0<ε) :
    ∃ r>0, ∀ᶠ a in atTop, budget C H a r < ε := by
  let E := exp (3*C*H)
  have p : 0<E := exp_pos _
  let r := ε/(2*E)
  have u : 0<r := by unfold r;positivity
  have i : r*E<ε := by
    unfold r
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ)<2*E)]
    linarith only [mul_pos h p]
  have k := (((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop C).const_add r).mul_const E
  rw [add_zero] at k
  exact ⟨r,u,k.eventually_lt_const i⟩

namespace Run
variable (w : Run k b M N D)
include w

theorem sub (h : Tendsto φ atTop atTop) :
    Run (k ∘ φ) (b ∘ φ) (M ∘ φ) (N ∘ φ) D := by
  obtain ⟨C,H,c,i,d,a,P,g⟩ := w.data
  exact ⟨w.long.comp h,C,H,c,i,d ∘ φ,a.comp h,P ∘ φ,
    g.mono fun _ f => ⟨f.1.comp h,f.2.1.comp h,h.eventually f.2.2⟩⟩

theorem neg : Run k b (-M) (-N) (-D) := by
  obtain ⟨C,H,c,i,d,a,P,g⟩ := w.data
  refine ⟨w.long,C,H,c,i,-d,a.neg,P,?_⟩
  filter_upwards [g] with t m
  exact ⟨by simpa only [Pi.neg_apply,neg_zero] using m.1.neg,by simpa only [Pi.neg_apply,neg_zero] using m.2.1.neg,
    m.2.2.mono fun _ u => ⟨u.1.neg,u.2⟩⟩

theorem lower (p : 0≤D) (h : 0<ε) :
    ∃ a, ∀ᶠ n in atTop, ∀ t∈Icc a (b n), -ε<M n t ∧ -ε<N n t := by
  obtain ⟨C,H,c,_,d,i,P,g⟩ := w.data
  obtain ⟨r,m,l⟩ := cheap C H (_root_.half_pos h)
  obtain ⟨a,⟨u,v,z⟩,e⟩ := (g.and l).exists
  refine ⟨a,?_⟩
  filter_upwards [z,i.eventually_const_lt ((neg_neg_of_pos m).trans_le p),
    u.eventually_const_lt (neg_neg_of_pos m),v.eventually_const_lt (neg_neg_of_pos m)]
    with n k y s j t a
  have b := k.1.lower m y.le s j k.2.1 a
  constructor <;> linarith only [h,b,e]

theorem positive (p : 0<D) : ∃ ε>0, ∀ᶠ n in atTop, ε<N n (b n) := by
  obtain ⟨C,H,c,l,d,i,P,g⟩ := w.data
  have u : 0<c*D/4 := by positivity
  obtain ⟨r,m,y⟩ := cheap C H u
  obtain ⟨a,⟨s,t,v⟩,e⟩ := (g.and y).exists
  refine ⟨_,u,?_⟩
  filter_upwards [v,i.eventually_const_lt (half_lt_self p),
    s.eventually_const_lt (neg_neg_of_pos m),t.eventually_const_lt (neg_neg_of_pos m),
    w.long.eventually (eventually_ge_atTop a)] with n k j x r h
  have z := (_root_.half_pos p).trans j
  obtain ⟨Z,hZ,o⟩ := k.2.2
  have b := k.1.signal m z.le x r k.2.1 h o
  linarith only [e,b,mul_le_mul hZ j.le (_root_.half_pos p).le (l.le.trans hZ)]

end Run
end PhaseOrder

end

/-! ## Uniform decay for zero forcing and the strict terminal sign rule -/

section
namespace PhaseOrder
variable {k b d t : ℕ → ℝ} {M N P : ℕ → ℝ → ℝ} {c C H D ε x a : ℝ} {φ : ℕ → ℕ}

def Vanishes (b : ℕ → ℝ) (M : ℕ → ℝ → ℝ) :=
  ∀ ε>0, ∃ a, ∀ᶠ n in atTop, ∀ t∈Icc a (b n), |M n t|<ε

def endValue (b : ℕ → ℝ) (M : ℕ → ℝ → ℝ) (n : ℕ) := M n (b n)

theorem Vanishes.terminal (p : Vanishes b M) (m : Tendsto b atTop atTop) :
    Tendsto (endValue b M) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨a,h⟩ := p ε e
  filter_upwards [h,m.eventually (eventually_ge_atTop a)] with n u j
  rw [Real.dist_eq,sub_zero]
  exact u _ (right_mem_Icc.mpr j)

namespace Run
variable (w : Run k b M N 0)
include w

theorem small (h : 0<ε) :
    ∃ a, ∀ᶠ n in atTop, ∀ t∈Icc a (b n), |M n t|<ε ∧ |N n t|<ε := by
  obtain ⟨s,u⟩ := w.lower le_rfl h
  obtain ⟨r,v⟩ := w.neg.lower (by simp) h
  refine ⟨max s r,?_⟩
  filter_upwards [u,v] with n l k t i
  have h := l t ⟨(le_max_left _ _).trans i.1,i.2⟩
  have j := k t ⟨(le_max_right _ _).trans i.1,i.2⟩
  simp only [Pi.neg_apply,neg_lt_neg_iff] at j
  exact ⟨abs_lt.mpr ⟨h.1,j.1⟩,abs_lt.mpr ⟨h.2,j.2⟩⟩

theorem vanish : Vanishes b M ∧ Vanishes b N := by
  constructor <;> intro ε h <;> obtain ⟨a,k⟩ := w.small h
  · exact ⟨a,k.mono fun _ l _ i => (l _ i).1⟩
  exact ⟨a,k.mono fun _ l _ i => (l _ i).2⟩

end Run

def Margin (d : ℕ → ℝ) := ∃ ε>0, ∀ᶠ n in atTop, ε<d n

structure Response (D : ℝ) (d : ℕ → ℝ) : Prop where
  positive : 0<D → Margin d
  negative : D<0 → Margin (-d)
  zero : D=0 → Tendsto d atTop (𝓝 0)

theorem Run.response (w : Run k b M N D) : Response D (endValue b N) := by
  refine ⟨fun i => w.positive i,fun i => w.neg.positive (neg_pos.mpr i),?_⟩
  rintro rfl
  exact w.vanish.2.terminal w.long

theorem Run.weak (w : Run k b M N D) (p : 0≤D) (h : 0<ε) :
    ∀ᶠ n in atTop, -ε<endValue b M n := by
  obtain ⟨s,u⟩ := w.lower p h
  filter_upwards [u,w.long.eventually (eventually_ge_atTop s)] with n k l
  exact (k _ (right_mem_Icc.mpr l)).1

end PhaseOrder

end

/-! ## Strict signs persist under positive rescaling and vanishing perturbations -/

section
namespace PhaseOrder
variable {k b d t : ℕ → ℝ} {M N P : ℕ → ℝ → ℝ} {c C H D ε x a : ℝ} {φ : ℕ → ℕ}

variable {f g h l p q : ℕ → ℝ} {U V K : ℝ}

theorem Margin.congr (w : Margin f) (u : f =ᶠ[atTop] g) : Margin g := by
  obtain ⟨ε,i,b⟩ := w
  exact ⟨ε,i,(b.and u).mono fun _ e => e.1.trans_eq e.2⟩

theorem Margin.not_zero (w : Margin f) (z : Tendsto f atTop (𝓝 0)) : False := by
  obtain ⟨ε,i,b⟩ := w
  obtain ⟨_,p,q⟩ := (b.and (z.eventually_lt_const i)).exists
  exact lt_asymm p q

theorem Margin.add (w : Margin f) (k : Tendsto g atTop (𝓝 0)) :
    Margin (fun n => f n+g n) := by
  obtain ⟨ε,i,b⟩ := w
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [b,k.eventually_const_lt (by linarith : -(ε/2)<0)] with n a h
  linarith only [a,h]

theorem Margin.mul (w : Margin f) (k : Tendsto g atTop (𝓝 1)) :
    Margin (fun n => g n*f n) := by
  obtain ⟨ε,i,b⟩ := w
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [b,k.eventually_const_lt (by norm_num : (1:ℝ)/2<1)] with n a h
  linarith only [mul_lt_mul_of_pos_right h (i.trans a),a]

namespace Response
variable (w : Response U f)
include w

theorem neg : Response (-U) (-f) := by
  refine ⟨fun h => w.negative (neg_pos.mp h),?_,?_⟩
  · intro h
    rw [neg_neg]
    exact w.positive (neg_neg_iff_pos.mp h)
  intro h
  have k := (w.zero (neg_eq_zero.mp h)).neg
  rw [neg_zero] at k
  exact k

theorem congr (a : f =ᶠ[atTop] g) : Response U g :=
  ⟨fun h => (w.positive h).congr a,fun h => (w.negative h).congr a.neg,
    fun h => (w.zero h).congr' a⟩

theorem perturb (a : Tendsto g atTop (𝓝 1)) (e : Tendsto h atTop (𝓝 0)) :
    Response U (fun n => g n*f n+h n) := by
  refine ⟨fun i => ((w.positive i).mul a).add e,?_,?_⟩
  · intro i
    have y := e.neg
    rw [neg_zero] at y
    refine (((w.negative i).mul a).add y).congr (Eventually.of_forall fun n => ?_)
    simp only [Pi.neg_apply];ring
  intro i
  simpa using (a.mul (w.zero i)).add e

theorem forces (p : Margin f) : 0<U := by
  rcases lt_trichotomy 0 U with a|a|a
  · exact a
  · exact False.elim (p.not_zero (w.zero a.symm))
  obtain ⟨_,l,k⟩ := p
  obtain ⟨_,y,r⟩ := w.negative a
  obtain ⟨n,b,c⟩ := (k.and r).exists
  rw [Pi.neg_apply] at c
  linarith only [l,y,b,c]

theorem implies (p : Response V g) (e : f =ᶠ[atTop] g) (i : 0<U) : 0<V :=
  p.forces ((w.positive i).congr e)

theorem iff_pos (p : Response V g) (e : f =ᶠ[atTop] g) : 0<U ↔ 0<V :=
  ⟨w.implies p e,p.implies w e.symm⟩

end Response
end PhaseOrder

end

/-! ## Stress matching and longitudinal position matching force both radius responses to vanish -/

section
namespace PhaseOrder
variable {k b d t : ℕ → ℝ} {M N P : ℕ → ℝ → ℝ} {c C H D ε x a : ℝ} {φ : ℕ → ℕ}

variable {f g h l p q : ℕ → ℝ} {U V K : ℝ}

theorem vanish_mul (u : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |g n|≤C) :
    Tendsto (fun n => f n*g n) atTop (𝓝 0) :=
  u.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a:=C)
    (h.mono fun _ i => by simpa using i))

theorem amplified (i : 0<U) (k : Tendsto f atTop (𝓝 1)) (m : Tendsto h atTop (𝓝 U))
    (q : 0<c) (r : ∀ᶠ n in atTop, c≤g n)
    (v : ∀ ε>0, ∀ᶠ n in atTop, -ε<l n) :
    Margin (fun n => f n*l n+h n*g n) := by
  have u : 0<U*c/8 := by positivity
  refine ⟨_,u,?_⟩
  filter_upwards [k.eventually_const_lt zero_lt_one,k.eventually_lt_const one_lt_two,
    m.eventually_const_lt (half_lt_self i),r,v _ u] with n a b m h e
  have d := mul_le_mul m.le h q.le ((_root_.half_pos i).le.trans m.le)
  linarith only [d,mul_lt_mul_of_pos_left e a,mul_lt_mul_of_pos_right b u,u]

/-- The amplitude equation only has a weak sign. Multiplying it by the
varying radius restores strictness because the base amplitude stays positive. -/
theorem Run.amplitude (w : Run k b M N (4*U/3)) (p : Tendsto f atTop (𝓝 1))
    (j : Tendsto h atTop (𝓝 U)) (a : 0<c)
    (l : ∀ᶠ n in atTop, c≤g n ∧ |g n|≤C) :
    Response U (fun n => f n*endValue b M n+h n*g n) := by
  have r := l.mono fun _ i => i.1
  refine ⟨?_,?_,?_⟩
  · intro i
    exact amplified i p j a r (fun _ e => w.weak (by linarith) e)
  · intro i
    have m := amplified (neg_pos.mpr i) p j.neg a r
      (l:=endValue b (-M)) (fun _ e => w.neg.weak (by linarith) e)
    refine m.congr (Eventually.of_forall fun n => ?_)
    simp only [endValue,Pi.neg_apply];ring
  rintro rfl
  rw [mul_zero,zero_div] at w
  have y := (p.mul (w.vanish.1.terminal w.long)).add (vanish_mul j (l.mono fun _ i => i.2))
  rwa [one_mul,zero_add] at y

theorem Run.longitudinal (w : Run k b M N (4*U/3)) :
    Response U (endValue b N) := by
  refine ⟨fun h => w.response.positive (by linarith),fun h => w.response.negative (by linarith),
    fun h => w.response.zero (by rw [h,mul_zero,zero_div])⟩

theorem cancel (a : Response U f) (b : Response V g)
    (x : Response U h) (y : Response V l) (m : f =ᶠ[atTop] g) (k : h =ᶠ[atTop] -l) :
    U=0 ∧ V=0 := by
  have p := a.iff_pos b m
  have q := x.iff_pos y.neg k
  have r := a.neg.iff_pos b.neg m.neg
  have s := x.neg.iff_pos y (by simpa using k.neg)
  constructor <;> grind

end PhaseOrder

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Run.positive
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Run.lower
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Run.vanish
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Run.response
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Response.perturb
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Response.iff_pos
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Run.amplitude
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.cancel
