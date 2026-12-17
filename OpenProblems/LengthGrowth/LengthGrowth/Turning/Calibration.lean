import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! # A clipped angular primitive for the elastic force -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Turning

/-- A periodic curvature jet written in any regular parameter. The weight
is the arclength density. Only matching endpoint values of k and v are used. -/
structure Slice (T : ℝ) (w k v f : ℝ → ℝ) : Prop where
  period_pos : 0 < T
  speed_pos : ∀ u, 0 < w u
  continuous_speed : Continuous w
  continuous_force : Continuous f
  curvature_deriv : ∀ u, HasDerivAt k (v u*w u) u
  gradient_deriv : ∀ u, HasDerivAt v ((f u-k u^3/2)*w u) u
  curvature_end : k T = k 0
  gradient_end : v T = v 0

def mass (T : ℝ) (w g : ℝ → ℝ) := ∫ u in 0..T, g u * w u

def length (T : ℝ) (w : ℝ → ℝ) := ∫ u in 0..T, w u

def dissipation (T : ℝ) (w k f : ℝ → ℝ) (a : ℝ) :=
  mass T w (fun u => (f u - a*k u)^2)

variable {T : ℝ} {w k v f : ℝ → ℝ}

theorem mass_const (T : ℝ) (w : ℝ → ℝ) (r : ℝ) :
    mass T w (fun _ => r) = r * length T w :=
  intervalIntegral.integral_const_mul r w

theorem mass_smul (T : ℝ) (w : ℝ → ℝ) (r : ℝ) (g : ℝ → ℝ) :
    mass T w (fun u => r*g u) = r * mass T w g := by
  simp only [mass, mul_assoc, intervalIntegral.integral_const_mul]

theorem mass_sub (T : ℝ) {g h : ℝ → ℝ} (cw : Continuous w)
    (cg : Continuous g) (ch : Continuous h) :
    mass T w (fun u => g u-h u) = mass T w g - mass T w h := by
  simp only [mass, sub_mul]
  exact intervalIntegral.integral_sub ((cg.mul cw).intervalIntegrable _ _)
    ((ch.mul cw).intervalIntegrable _ _)

theorem mass_add (T : ℝ) {g h : ℝ → ℝ} (cw : Continuous w)
    (cg : Continuous g) (ch : Continuous h) :
    mass T w (fun u => g u+h u) = mass T w g + mass T w h := by
  simp only [mass, add_mul]
  exact intervalIntegral.integral_add ((cg.mul cw).intervalIntegrable _ _)
    ((ch.mul cw).intervalIntegrable _ _)

namespace Slice
variable (c : Slice T w k v f)
include c

theorem continuous_curvature : Continuous k :=
  continuous_iff_continuousAt.mpr (fun u => (c.curvature_deriv u).continuousAt)

theorem continuous_gradient : Continuous v :=
  continuous_iff_continuousAt.mpr (fun u => (c.gradient_deriv u).continuousAt)

theorem length_pos : 0 < length T w :=
  intervalIntegral.integral_pos c.period_pos c.continuous_speed.continuousOn
    (fun u _ => (c.speed_pos u).le)
    ⟨0,left_mem_Icc.mpr c.period_pos.le,c.speed_pos 0⟩

theorem nonneg {g : ℝ → ℝ} (h : ∀ u ∈ Icc 0 T, 0 ≤ g u) :
    0 ≤ mass T w g :=
  intervalIntegral.integral_nonneg c.period_pos.le fun u hu =>
    mul_nonneg (h u hu) (c.speed_pos u).le

theorem vanish {g : ℝ → ℝ} (cg : Continuous g)
    (h : ∀ u ∈ Icc 0 T, 0 ≤ g u) (hz : mass T w g = 0) :
    ∀ u ∈ Icc 0 T, g u = 0 := by
  intro u hu
  by_contra ne
  exact (intervalIntegral.integral_pos c.period_pos
    (cg.mul c.continuous_speed).continuousOn
    (fun x hx => mul_nonneg (h x (Ioc_subset_Icc_self hx)) (c.speed_pos x).le)
    ⟨u,hu,mul_pos (lt_of_le_of_ne (h u hu) (Ne.symm ne)) (c.speed_pos u)⟩).ne' hz

theorem constant_force (hk : ∀ u ∈ Icc 0 T, k u = m) :
    ∀ u ∈ Icc 0 T, f u = m^3/2 := by
  have hi : EqOn k (fun _ => m) (Ioo 0 T) :=
    fun u hu => hk u (Ioo_subset_Icc_self hu)
  have hv : EqOn v (fun _ => 0) (Ioo 0 T) := by
    intro u hu
    have eq := (c.curvature_deriv u).unique ((hasDerivAt_const u m).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hi))
    exact (mul_eq_zero.mp eq).resolve_right (c.speed_pos u).ne'
  have hf : EqOn f (fun _ => m^3/2) (Ioo 0 T) := by
    intro u hu
    have eq := (c.gradient_deriv u).unique ((hasDerivAt_const u 0).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hv))
    rw [hi hu] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (c.speed_pos u).ne')
  have h := hf.closure c.continuous_force continuous_const
  rw [closure_Ioo c.period_pos.ne] at h
  exact fun _ hu => h hu

end Slice

end LengthGrowth.Turning

namespace LengthGrowth.Turning

/-! A comparison lemma on two closed sets. It does not require a finite
number of switching points or differentiability of the glued function. -/
namespace Patch

open Filter Topology

theorem one_side {A : Set ℝ} {H p : ℝ → ℝ} (hc : IsClosed A) (he : EqOn H p A)
    (hd : ∀ x ∈ A, ∃ d : ℝ, HasDerivAt p d x ∧ 0 < d) (x : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x+t ∈ A → H x < H (x+t) := by
  by_cases h : x ∈ A
  · obtain ⟨d,dp,hp⟩ := hd x h
    have hinc := dp.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
    filter_upwards [hinc,self_mem_nhdsWithin] with t ht pt
    intro hxt
    rw [he h,he hxt]
    have tpos : 0 < t := pt
    change 0 < t⁻¹ • (p (x+t) - p x) at ht
    rw [smul_eq_mul] at ht
    exact sub_pos.mp (pos_of_mul_pos_right ht (inv_pos.mpr tpos).le)
  · have ht : Tendsto (fun t => x+t) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      simpa [ContinuousWithinAt] using (continuous_const.add continuous_id).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) (f := fun t => x + t)
    filter_upwards [ht.eventually (hc.isOpen_compl.eventually_mem h)] with t ht
    exact fun ha => (ht ha).elim

theorem comparison {A B : Set ℝ} {H p q : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (ca : IsClosed A) (cb : IsClosed B) (cov : ∀ x, x ∈ A ∨ x ∈ B)
    (ea : EqOn H p A) (eb : EqOn H q B)
    (da : ∀ x ∈ A, ∃ d : ℝ, HasDerivAt p d x ∧ 0 < d)
    (db : ∀ x ∈ B, ∃ d : ℝ, HasDerivAt q d x ∧ 0 < d) :
    H 0 ≤ H T := by
  have cp : ContinuousOn p A := fun x hx => by
    obtain ⟨_,dp,_⟩ := da x hx
    exact dp.continuousAt.continuousWithinAt
  have cq : ContinuousOn q B := fun x hx => by
    obtain ⟨_,dq,_⟩ := db x hx
    exact dq.continuousAt.continuousWithinAt
  have ch := (cp.congr ea).union_of_isClosed (cq.congr eb) ca cb
  rw [show A ∪ B = univ from eq_univ_of_forall cov, continuousOn_univ] at ch
  obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT.le) ch.continuousOn
  by_cases he : x = T
  · rw [← he]
    exact mx (left_mem_Icc.mpr hT.le)
  have hxt := lt_of_le_of_ne hx.2 he
  have sm : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (T-x) :=
    (nhdsGT_basis_of_exists_gt ⟨T,hT⟩).mem_of_mem (sub_pos.mpr hxt)
  obtain ⟨t,⟨pt,st⟩,ha,hb⟩ :=
    (sm.and ((one_side ca ea da x).and (one_side cb eb db x))).exists
  exact ((mx (show x+t ∈ Icc 0 T from ⟨by linarith [hx.1],by linarith⟩)).not_gt
    ((cov (x+t)).elim ha hb)).elim

end Patch

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Patch

open Filter Topology

/-- The endpoint estimate for a continuous choice of two primitives
that may switch an arbitrary number of times. -/
theorem integral_bound {A B : Set ℝ} {h p q g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (ca : IsClosed A) (cb : IsClosed B) (cov : ∀ x, x ∈ A ∨ x ∈ B)
    (ea : EqOn h p A) (eb : EqOn h q B)
    (da : ∀ x ∈ A, ∃ d : ℝ, HasDerivAt p d x ∧ d ≤ g x)
    (db : ∀ x ∈ B, ∃ d : ℝ, HasDerivAt q d x ∧ d ≤ g x)
    (cg : Continuous g) : h T - h 0 ≤ ∫ x in 0..T, g x := by
  let J := fun x => ∫ t in 0..x, g t
  have dj : ∀ x, HasDerivAt J (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 x)
      cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  apply le_of_forall_pos_le_add
  intro ε he
  let r := ε/T
  have hr : 0 < r := div_pos he hT
  let G := fun (u : ℝ → ℝ) (x : ℝ) => J x - u x + r*x
  have dg (x : ℝ) (p : ℝ → ℝ) (hp : ∃ d : ℝ, HasDerivAt p d x ∧ d ≤ g x) :
      ∃ d : ℝ, HasDerivAt (G p) d x ∧ 0 < d := by
    obtain ⟨d,dp,hp⟩ := hp
    refine ⟨_, ((dj x).sub dp).add ((hasDerivAt_id' x).const_mul r), ?_⟩
    linarith
  have hh := comparison (H := G h) (p := G p) (q := G q) hT ca cb cov
    (fun x hx => by simp only [G,ea hx])
    (fun x hx => by simp only [G,eb hx])
    (fun x hx => dg x p (da x hx)) (fun x hx => dg x q (db x hx))
  have hrT : r*T = ε := div_mul_cancel₀ _ hT.ne'
  simp only [G,J,intervalIntegral.integral_same,hrT,mul_zero] at hh
  linarith only [hh]

end Patch

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Clip

/-- Both bounds follow by sandwiching the derivative on a positive interval. -/
theorem atan_sandwich {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t^2) ≤ Real.arctan t ∧ Real.arctan t ≤ t := by
  let r := fun u : ℝ => 1 / (1+u^2)
  have cr : Continuous r := continuous_const.div (continuous_const.add
    (continuous_id.pow 2)) (fun u => by dsimp; positivity)
  have e : (∫ u in (0:ℝ)..t, r u) = Real.arctan t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.arctan) (fun u _ => Real.hasDerivAt_arctan u)
        (cr.intervalIntegrable _ _),Real.arctan_zero,sub_zero]
  rw [← e]
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => r t) ht
      intervalIntegrable_const (cr.intervalIntegrable _ _) (fun u hu => by
        unfold r
        exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact hu.1; exact hu.2))
    simpa [intervalIntegral.integral_const, smul_eq_mul,r,div_eq_mul_inv] using h
  · have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (1 : ℝ)) ht
      (cr.intervalIntegrable _ _) intervalIntegrable_const (fun u _ => by
        unfold r
        exact div_le_self zero_le_one (by simp [sq_nonneg]))
    simpa [intervalIntegral.integral_const,smul_eq_mul] using h

theorem atan_product (t : ℝ) :
    t^2 / (1+t^2) ≤ t * Real.arctan t ∧ t * Real.arctan t ≤ t^2 := by
  have hs (z : ℝ) (hz : 0 ≤ z) :
      z^2 / (1+z^2) ≤ z * Real.arctan z ∧ z * Real.arctan z ≤ z^2 := by
    obtain ⟨h,g⟩ := atan_sandwich hz
    rw [sq] at h
    rw [sq, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h hz, mul_le_mul_of_nonneg_left g hz⟩
  rcases le_total 0 t with h|h
  · exact hs t h
  · simpa [Real.arctan_neg] using hs (-t) (neg_nonneg.mpr h)

end Clip

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Clip

def phi (d A v : ℝ) := d * Real.arctan (2*v/A)

def direct (d A v : ℝ) : Prop := A ≤ 2*d ∧ v^2 ≤ v*phi d A v

def angular (d A v : ℝ) : Prop :=
  2*d*A ≤ A^2 + 4*v^2 ∧ v*phi d A v ≤ v^2

noncomputable def primitive (d A v : ℝ) := by
  classical
  exact if direct d A v then v else phi d A v

variable {d A : ℝ}

theorem sandwich (hd : 0 < d) (hp : 0 < A) (v : ℝ) :
    v^2*(2*d*A)/(A^2 + 4*v^2) ≤ v*phi d A v ∧ v*phi d A v ≤ v^2*(2*d)/A := by
  let t := 2*v/A
  let b := d*A/2
  have hb : 0 < b := by unfold b; positivity
  have e : v*phi d A v = b*(t*Real.arctan t) := by
    unfold phi b t
    field_simp
  rw [e]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (atan_product t).1 hb.le)
    apply le_of_eq
    unfold b t
    field_simp
    ring
  · apply le_trans (mul_le_mul_of_nonneg_left (atan_product t).2 hb.le)
    apply le_of_eq
    unfold b t
    field_simp

/-- The extra closed conditions at v = 0 avoid the need for a separate
argument about the order of each critical point. -/
theorem cover (hd : 0 < d) (hp : 0 < A) (v : ℝ) :
    direct d A v ∨ angular d A v := by
  obtain ⟨lo,hi⟩ := sandwich hd hp v
  have hr : 0 < A^2 + 4*v^2 := by positivity
  by_cases hv : v = 0
  · subst v
    rcases le_total A (2*d) with h|h
    · exact Or.inl ⟨h, by simp⟩
    · exact Or.inr ⟨by nlinarith [mul_le_mul_of_nonneg_right h hp.le], by simp⟩
  have hsq := sq_pos_of_ne_zero hv
  rcases le_total (v^2) (v*phi d A v) with h|h
  · left
    have he := (le_div_iff₀ hp).mp (h.trans hi)
    exact ⟨le_of_mul_le_mul_left he hsq,h⟩
  · right
    have he := (div_le_iff₀ hr).mp (lo.trans h)
    exact ⟨le_of_mul_le_mul_left he hsq,h⟩

theorem first {v : ℝ} (h : direct d A v) : primitive d A v = v := by
  classical
  simp [primitive,h]

theorem second {v : ℝ} (h : angular d A v) : primitive d A v = phi d A v := by
  classical
  by_cases g : direct d A v
  · rw [first g]
    by_cases hv : v = 0
    · simp [phi,hv]
    · apply mul_left_cancel₀ hv
      rw [←sq]
      exact le_antisymm g.2 h.2
  · simp [primitive,g]

end Clip

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Clip

/-- Width of the angular regularization. -/
def width (m a : ℝ) := max (m^2) (-2*a)

def base (m a x : ℝ) := x^2 + width m a

def gain (m a : ℝ) := (3*m^2-2*a)/2

/-- A bounded, scale-invariant distance from the reference curvature. -/
def distance (m x : ℝ) := (x-m)^2 / (2*(x^2+m^2))

def penalty (m x : ℝ) := m^3 * distance m x

variable {m a : ℝ}

theorem base_floor (m a x : ℝ) : x^2 + m^2 ≤ base m a x :=
  add_le_add_right (le_max_left _ _) _

theorem base_pos (hm : 0 < m) (a x : ℝ) : 0 < base m a x :=
  lt_of_lt_of_le (by positivity) (base_floor m a x)

theorem gain_pos (hm : 0 < m) (ha : 2*a ≤ m^2) : 0 < gain m a := by
  unfold gain
  nlinarith

theorem gain_width (hm : 0 < m) (ha : 2*a ≤ m^2) :
    0 ≤ gain m a * (width m a + 2*a) ∧
    gain m a * (width m a + 2*a) ≤ 2*m^4 := by
  constructor
  · apply mul_nonneg (gain_pos hm ha).le
    have h : -2*a ≤ width m a := le_max_right _ _
    linarith
  · rcases le_total (m^2) (-2*a) with h|h
    · rw [width,max_eq_right h]
      ring_nf
      positivity
    · rw [width,max_eq_left h,gain]
      linarith only [sq_nonneg (m^2-2*a)]

theorem distance_bounds (hm : 0 < m) (x : ℝ) :
    0 ≤ distance m x ∧ distance m x ≤ 1 := by
  unfold distance
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [sq_nonneg (x+m)]

theorem direct_penalty (hm : 0 < m) {x v : ℝ}
    (h : direct (gain m a) (base m a x) v) :
    penalty m x ≤ (x-m)^2*(x+2*m)/2 := by
  have ht := h.1
  have hw : -2*a ≤ width m a := le_max_right _ _
  unfold base gain at ht
  have hx : 0 ≤ x + 7*m/4 := by
    by_contra! hn
    nlinarith [sq_pos_of_pos hm, mul_neg_of_pos_of_neg hm hn, sq_nonneg (x+7*m/4)]
  have hp : 0 ≤ x^2+m*x/4+9*m^2/16 := by
    nlinarith only [sq_nonneg (x+m/8),sq_nonneg m]
  have e : m^3 ≤ (x+2*m)*(x^2+m^2) := by
    linarith only [mul_nonneg hx hp, pow_nonneg hm.le 3]
  unfold penalty distance
  field_simp
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (x-m))]

end Clip

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Clip

variable {m a : ℝ}

def normSq (m a x v : ℝ) := (base m a x)^2 + 4*v^2

def drift (m a x v : ℝ) :=
  gain m a * (width m a + 2*a) * x * base m a x / normSq m a x v

def fraction (m a x v : ℝ) := 2*gain m a*base m a x / normSq m a x v

theorem norm_pos (hm : 0 < m) (a x v : ℝ) : 0 < normSq m a x v := by
  have hp := base_pos hm a x
  unfold normSq
  positivity

/-- No switching assumption is needed to control the drift. -/
theorem angular_penalty (hm : 0 < m) (ha : 2*a ≤ m^2) (x v : ℝ) :
    penalty m x + drift m a x v ≤ m^3 := by
  obtain ⟨hp,hle⟩ := gain_width hm ha
  have hw := base_pos hm a x
  have hd := norm_pos hm a x v
  rcases le_total x 0 with hx|hx
  · have hn : drift m a x v ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp hx) hw.le) hd.le
    have hg := mul_le_mul_of_nonneg_left (distance_bounds hm x).2 (pow_nonneg hm.le 3)
    unfold penalty
    linarith
  · have hden : base m a x * (x^2+m^2) ≤ normSq m a x v := by
      unfold normSq
      linarith only [mul_le_mul_of_nonneg_left (base_floor m a x) hw.le,sq_nonneg v]
    have bound : drift m a x v ≤ 2*m^4*x / (x^2+m^2) := by
      unfold drift
      rw [div_le_div_iff₀ hd (by positivity)]
      calc
        _ ≤ 2*m^4 * x * base m a x * (x^2+m^2) := by gcongr
        _ = 2*m^4*x * (base m a x * (x^2+m^2)) := by ring
        _ ≤ _ := by gcongr
    apply le_trans (add_le_add_right bound (penalty m x))
    unfold penalty distance
    field_simp
    linarith only [sq_nonneg (x-m)]

theorem fraction_bounds (hm : 0 < m) (ha : 2*a ≤ m^2) {x v : ℝ}
    (h : angular (gain m a) (base m a x) v) :
    0 ≤ fraction m a x v ∧ fraction m a x v ≤ 1 := by
  have hd := norm_pos hm a x v
  have hp := base_pos hm a x
  have hg := gain_pos hm ha
  unfold fraction
  exact ⟨by positivity, (div_le_one hd).mpr h.1⟩

end Clip

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Clip

variable {m a : ℝ}

/-- The signed majorant for the derivative of the glued primitive. -/
def budget (m a x f : ℝ) :=
  max (f-a*x) 0 - gain m a*x + m^3 - penalty m x

theorem direct_budget (hm : 0 < m) {x v : ℝ}
    (h : direct (gain m a) (base m a x) v) (f : ℝ) :
    f-x^3/2 ≤ budget m a x f := by
  have e := direct_penalty hm h
  unfold budget gain
  linarith only [e, le_max_left (f-a*x) 0]

theorem angular_budget (hm : 0 < m) (ha : 2*a ≤ m^2) {x v : ℝ}
    (h : angular (gain m a) (base m a x) v) (f : ℝ) :
    fraction m a x v * (f-a*x) - gain m a*x + drift m a x v ≤ budget m a x f := by
  obtain ⟨hn,hu⟩ := fraction_bounds hm ha h
  have e : fraction m a x v * (f-a*x) ≤ max (f-a*x) 0 := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hn)
    exact mul_le_of_le_one_left (le_max_right _ _) hu
  unfold budget
  linarith only [e,angular_penalty hm ha x v]

def gauge (m a : ℝ) (k v : ℝ → ℝ) (u : ℝ) :=
  phi (gain m a) (base m a (k u)) (v u)

/-- Exact derivative on the angular branch, before any inequalities. -/
theorem gauge_deriv (hm : 0 < m) (a : ℝ)
    {k v : ℝ → ℝ} {u w f : ℝ}
    (hk : HasDerivAt k (v u*w) u) (hv : HasDerivAt v ((f-k u^3/2)*w) u) :
    HasDerivAt (gauge m a k v)
      ((fraction m a (k u) (v u) * (f-a*k u) - gain m a*k u +
        drift m a (k u) (v u)) * w) u := by
  have hw := (base_pos hm a (k u)).ne'
  have hd := (norm_pos hm a (k u) (v u)).ne'
  have hw' : HasDerivAt (fun z => base m a (k z))
      (2 * k u * (v u*w)) u := by
    simpa [base] using (hk.pow 2).add_const (width m a)
  have dh := (((hv.const_mul 2).div hw' hw).arctan).const_mul (gain m a)
  apply dh.congr_deriv
  change gain m a * (1 / (1 + (2*v u / base m a (k u))^2) * _) = _
  have aux : 1 + (2*v u / base m a (k u))^2 =
      normSq m a (k u) (v u) / base m a (k u)^2 := by
    unfold normSq
    field_simp
    ring
  rw [aux]
  unfold drift fraction
  field_simp
  unfold normSq base
  ring

end Clip

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Clip

def regionOne (m a : ℝ) (k v : ℝ → ℝ) : Set ℝ :=
  {u | direct (gain m a) (base m a (k u)) (v u)}

def regionTwo (m a : ℝ) (k v : ℝ → ℝ) : Set ℝ :=
  {u | angular (gain m a) (base m a (k u)) (v u)}

def glue (m a : ℝ) (k v : ℝ → ℝ) (u : ℝ) :=
  primitive (gain m a) (base m a (k u)) (v u)

variable {m : ℝ} {k v : ℝ → ℝ}

theorem closed_regions (hm : 0 < m) (a : ℝ) (ck : Continuous k) (cv : Continuous v) :
    IsClosed (regionOne m a k v) ∧ IsClosed (regionTwo m a k v) := by
  have cb : Continuous (fun u => base m a (k u)) := (ck.pow 2).add continuous_const
  have cg : Continuous (gauge m a k v) :=
    continuous_const.mul (Real.continuous_arctan.comp (((continuous_const (y := (2:ℝ))).mul cv).div cb
      (fun u => (base_pos hm a (k u)).ne')))
  constructor
  · exact (isClosed_le cb (continuous_const (y := 2*gain m a))).inter
      (isClosed_le (cv.pow 2) (cv.mul cg))
  · exact (isClosed_le ((continuous_const (y := 2*gain m a)).mul cb)
      ((cb.pow 2).add ((continuous_const (y := (4:ℝ))).mul (cv.pow 2)))).inter
      (isClosed_le (cv.mul cg) (cv.pow 2))

theorem continuous_distance (hm : m ≠ 0) (ck : Continuous k) :
    Continuous (fun u => distance m (k u)) := by
  unfold distance
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro u
  positivity

end Clip

open Clip
namespace Slice

variable {T m a b : ℝ} {w k v f : ℝ → ℝ} (c : Slice T w k v f)
include c

theorem budget_nonneg (hm : 0 < m) (ha : 2*a ≤ m^2) :
    0 ≤ mass T w (fun u => budget m a (k u) (f u)) := by
  have ck := c.continuous_curvature
  have cv := c.continuous_gradient
  have cf := c.continuous_force
  have cw := c.continuous_speed
  have cd := continuous_distance hm.ne' ck
  obtain ⟨hc,he⟩ := closed_regions hm a ck cv
  have e : glue m a k v T - glue m a k v 0 = 0 := by
    simp [glue,c.curvature_end,c.gradient_end]
  rw [←e]
  apply Patch.integral_bound (h := glue m a k v) (p := v) (q := gauge m a k v)
    c.period_pos hc he (fun u => cover (gain_pos hm ha) (base_pos hm a (k u)) (v u))
    (fun _ h => first h) (fun _ h => second h)
  · intro u hu
    exact ⟨_,c.gradient_deriv u,mul_le_mul_of_nonneg_right
      (direct_budget hm hu (f u)) (c.speed_pos u).le⟩
  · intro u hu
    exact ⟨_,gauge_deriv hm a (c.curvature_deriv u) (c.gradient_deriv u),
      mul_le_mul_of_nonneg_right (angular_budget hm ha hu (f u)) (c.speed_pos u).le⟩
  · unfold budget penalty
    fun_prop

end Slice

end LengthGrowth.Turning

#print axioms LengthGrowth.Turning.Slice.vanish
#print axioms LengthGrowth.Turning.Patch.comparison
#print axioms LengthGrowth.Turning.Patch.integral_bound
#print axioms LengthGrowth.Turning.Clip.atan_product
#print axioms LengthGrowth.Turning.Clip.cover
#print axioms LengthGrowth.Turning.Clip.second
#print axioms LengthGrowth.Turning.Clip.direct_penalty
#print axioms LengthGrowth.Turning.Clip.angular_penalty
#print axioms LengthGrowth.Turning.Clip.fraction_bounds
#print axioms LengthGrowth.Turning.Clip.gauge_deriv
#print axioms LengthGrowth.Turning.Clip.angular_budget
#print axioms LengthGrowth.Turning.Slice.budget_nonneg
