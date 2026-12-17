import Migration.Stress.Interval

/-! Two-point control of curvature on an arc with a slowly varying stress. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- The only information about the arc used in the two-point estimate. -/
structure Band (K D : ℝ → ℝ) (m v R : ℝ) : Prop where
  hm : 0 < m
  hv : 0 < v
  hr : 0 < R
  h0 : |K 0| = m
  init : m^2 ≤ 2*v
  diff : ∀ x, HasDerivAt K (D x) x
  upper : ∀ x ∈ Icc 0 R, |D x| ≤ 3*v/2
  lower : ∀ x ∈ Icc 0 R, v^2 ≤ K x^4 + 4*(D x)^2

namespace Band

variable {K D : ℝ → ℝ} {m v R : ℝ} (p : Band K D m v R)
include p

theorem cont : Continuous K :=
  continuous_iff_continuousAt.mpr fun x => (p.diff x).continuousAt

theorem lip {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ R) (h : x ≤ y) :
    |K y - K x| ≤ 3*v/2 * (y-x) := by
  rcases h.eq_or_lt with e | h
  · simp [e]
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope K D h p.cont.continuousOn (fun t _ => p.diff t)
  have q := p.upper t ⟨hx.trans ht.1.le,ht.2.le.trans hy⟩
  rw [eq,abs_div,abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)] at q
  exact q

theorem start {x : ℝ} (hx : x ∈ Icc (0:ℝ) R) (hs : x ≤ m/(2*v)) :
    m^2 ≤ 50*(K x)^2 := by
  have h := p.lip le_rfl hx.2 hx.1
  have q : m - |K x| ≤ |K x - K 0| := by
    rw [← p.h0,abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  have hv := p.hv
  rw [le_div_iff₀ (by positivity)] at hs
  have a : m ≤ 4 * |K x| := by linarith
  have e := pow_le_pow_left₀ p.hm.le a 2
  rw [mul_pow,sq_abs] at e
  nlinarith only [e,sq_nonneg (K x)]

theorem pair {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R) (h : b-a = m/(2*v)) :
    m^2 ≤ 50 * ((K a)^2 + (K b)^2) := by
  have hm := p.hm
  have hv := p.hv
  have h' : (b-a)*(2*v) = m := (eq_div_iff (by positivity)).mp h
  have hlt : a < b := sub_pos.mp (h.symm ▸ (show 0 < m/(2*v) by positivity))
  by_contra! bad
  have hs : |K a| + |K b| < m / 5 := by
    by_contra! big
    have e := pow_le_pow_left₀ (show 0 ≤ m/5 by positivity) big 2
    nlinarith only [e,bad,sq_abs (K a),sq_abs (K b),sq_nonneg (|K a| - |K b|)]
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope K D hlt p.cont.continuousOn (fun t _ => p.diff t)
  have l := p.lip ha (ht.2.le.trans hb) ht.1.le
  have r := p.lip (ha.trans ht.1.le) hb ht.2.le
  have al : |K t| - |K a| ≤ |K t - K a| := abs_sub_abs_le_abs_sub _ _
  have ar : |K t| - |K b| ≤ |K b - K t| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have ku : |K t| ≤ m/2 := by linarith
  have du : |D t| ≤ 2*v/5 := by
    rw [eq,abs_div,abs_of_pos (sub_pos.mpr hlt),div_le_iff₀ (sub_pos.mpr hlt)]
    linarith only [h',hs,abs_sub (K b) (K a)]
  have ht' : t ∈ Icc 0 R := ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
  have k2 : K t ^ 2 ≤ v/2 := by
    have c := pow_le_pow_left₀ (abs_nonneg _) ku 2
    rw [sq_abs] at c
    linarith only [c,p.init]
  have k4 := pow_le_pow_left₀ (sq_nonneg _) k2 2
  have d2 := pow_le_pow_left₀ (abs_nonneg _) du 2
  rw [sq_abs] at d2
  nlinarith only [p.lower t ht',k4,d2,sq_pos_of_pos hv]

end Band

end

section

open Real MeasureTheory
open scoped Interval

namespace Band

variable {K D : ℝ → ℝ} {m v R : ℝ} (p : Band K D m v R)
include p

/-- A fixed displacement on the arc suffices. There is no decomposition
into nodal domains and no lower bound on the total arc length. -/
theorem mass :
    R*m^2 ≤ 100 * ∫ x in (0:ℝ)..R, K x ^ 2 := by
  let h := m/(2*v)
  have hm := p.hm
  have hv := p.hv
  have hr := p.hr
  have hh : 0 < h := by unfold h; positivity
  have c : Continuous (fun x => K x ^ 2) := p.cont.pow 2
  have init (z : ℝ) (hz : z ≤ R) (hz' : z ≤ h) (hz0 : 0 ≤ z) :
      z * m^2 ≤ 50 * ∫ x in (0:ℝ)..z, K x ^ 2 := by
    have q := intervalIntegral.integral_mono_on (μ := volume) (g := fun x => 50 * K x^2) hz0
      ((continuous_const (y := m^2)).intervalIntegrable _ _) ((continuous_const.mul c :
        Continuous (fun x => (50:ℝ)* K x ^ 2)).intervalIntegrable _ _)
      (fun x hx => p.start ⟨hx.1,hx.2.trans hz⟩ (hx.2.trans hz'))
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,
      intervalIntegral.integral_const_mul] at q
    exact q
  rcases le_total R h with a | a
  · have z := init R le_rfl a hr.le
    linarith only [z,mul_pos hr (sq_pos_of_pos hm)]
  have cp : Continuous (fun x => K (x-h)^2) := c.comp (continuous_id.sub continuous_const)
  have q := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x => 50*(K (x-h)^2 + K x^2)) a
    ((continuous_const (y := m^2)).intervalIntegrable _ _)
    (((continuous_const (y := (50:ℝ))).mul (cp.add c)).intervalIntegrable _ _)
    (fun x hx => p.pair (a := x-h) (sub_nonneg.mpr hx.1) hx.2 (by change x-(x-h)=h; ring))
  simp only [intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (cp.intervalIntegrable ..) (c.intervalIntegrable ..)] at q
  have shift := intervalIntegral.integral_comp_sub_right (a := h) (b := R)
    (fun x => K x ^ 2) h
  rw [sub_self] at shift
  rw [shift] at q
  have sum := intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := h) (c := R)
    (μ := volume) (c.intervalIntegrable ..) (c.intervalIntegrable ..)
  have inc := sq_mono p.cont (a := 0) (c := 0) le_rfl (sub_nonneg.mpr a) (sub_le_self R hh.le)
  linarith only [q,sum,inc,init h a le_rfl hh.le]

end Band

end

section

open Real MeasureTheory
open scoped Interval

namespace Jet
variable (p : Jet)

theorem cV : Continuous p.V := continuous_iff_continuousAt.mpr fun x => (p.V_deriv x).continuousAt

theorem energy_nn {l : ℝ} (hl : 0 ≤ l) : 0 ≤ p.energy l :=
  div_nonneg (intervalIntegral.integral_nonneg_of_forall hl (fun _ => sq_nonneg _)) (by norm_num)

theorem diss_nn {l : ℝ} (hl : 0 ≤ l) : 0 ≤ p.diss l :=
  intervalIntegral.integral_nonneg_of_forall hl (fun _ => sq_nonneg _)

theorem point (s : ℝ) : |p.k s|^2 ≤ 2*‖p.V s‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,p.V_norm]
  nlinarith only [sq_nonneg (p.dk s)]

/-- A scale-free L¹ estimate. Only the amount of force on this arc matters. -/
theorem band {R : ℝ} (hr : 0 < R) (hk : 0 < |p.k 0|)
    (small : ∀ s ∈ Icc (0:ℝ) R, (∫ x in (0:ℝ)..s, |p.F x|) ≤ ‖p.V 0‖/2) :
    Band p.k p.dk |p.k 0| ‖p.V 0‖ R := by
  have v : 0 < ‖p.V 0‖ := by linarith only [p.point 0,sq_pos_of_pos hk]
  have close (x : ℝ) (hx : x ∈ Icc (0:ℝ) R) : |‖p.V x‖ - ‖p.V 0‖| ≤ ‖p.V 0‖/2 :=
    (abs_norm_sub_norm_le _ _).trans ((p.V_change hx.1).trans (small x hx))
  refine ⟨hk,v,hr,rfl,p.point 0,p.d0,?_,?_⟩
  · intro x hx
    have d : |p.dk x| ≤ ‖p.V x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sq_abs,p.V_norm]
      exact le_add_of_nonneg_right (by positivity)
    linarith only [d,(abs_le.mp (close x hx)).2]
  · intro x hx
    have h : ‖p.V 0‖ ≤ 2 * ‖p.V x‖ := by linarith only [(abs_le.mp (close x hx)).1]
    have a := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,p.V_norm x] at a
    linarith only [a]

theorem local_L1 {l : ℝ} (hl : 0 < l) :
    l * |p.k 0|^2 ≤ 200 * p.energy l ∨
      |p.k 0|^2 ≤ 4 * ∫ x in (0:ℝ)..l, |p.F x| := by
  by_cases hk : 0 < |p.k 0|
  · by_cases h : (∫ x in (0:ℝ)..l, |p.F x|) ≤ ‖p.V 0‖/2
    · have a := p.band hl hk fun s hs =>
        le_trans (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Eventually.of_forall fun _ => abs_nonneg _) (p.cF.abs.intervalIntegrable _ _)) h
      left
      unfold energy
      linarith only [a.mass]
    · right
      linarith only [h,p.point 0]
  · left
    have e := le_antisymm (le_of_not_gt hk) (abs_nonneg (p.k 0))
    rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by norm_num) (p.energy_nn hl.le)

theorem local_mass {l R : ℝ} (hr : 0 < R) (hl : R ≤ l)
    (small : 16 * R * p.diss l ≤ |p.k 0|^4) :
    R * |p.k 0|^2 ≤ 200 * p.energy l := by
  have en : 0 ≤ p.energy l := p.energy_nn (hr.le.trans hl)
  by_cases hk : 0 < |p.k 0|
  · have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) R) :
        (∫ x in (0:ℝ)..s, |p.F x|) ≤ ‖p.V 0‖/2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have q := sq_mass hs.1 p.cF
      rw [sub_zero] at q
      have a := sq_mono p.cF le_rfl hs.1 (hs.2.trans hl)
      have d := mul_le_mul hs.2 a (intervalIntegral.integral_nonneg_of_forall hs.1
        (μ := volume) (fun x => sq_nonneg (p.F x))) hr.le
      have b := pow_le_pow_left₀ (sq_nonneg _) (p.point 0) 2
      rw [← pow_mul,show 2*2 = (4:ℕ) from rfl] at b
      unfold diss at small
      linarith only [q,d,small,b]
    have a := p.band hr hk h
    have b := sq_mono p.ck le_rfl hr.le hl
    unfold energy
    linarith only [b,a.mass]
  · have e := le_antisymm (le_of_not_gt hk) (abs_nonneg (p.k 0))
    simp only [e,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by norm_num) en

/-- Pointwise curvature on a one-sided test arc. There is no term involving
a negative power of length alone. Both alternatives are scale invariant. -/
theorem local_L2 {l : ℝ} (hl : 0 < l) :
    l * |p.k 0|^2 ≤ 200 * p.energy l ∨
      |p.k 0|^6 ≤ 3200 * p.energy l * p.diss l := by
  rcases le_or_gt (16*l*p.diss l) (|p.k 0|^4) with h | h
  · exact Or.inl (p.local_mass hl le_rfl h)
  right
  have hd : 0 < p.diss l := by
    by_contra! bad
    exact (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) bad).trans
      (by positivity))) h
  rcases eq_or_lt_of_le (abs_nonneg (p.k 0)) with z | hk
  · rw [← z,zero_pow (by decide : 6 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (p.energy_nn hl.le)) hd.le
  let R := |p.k 0|^4/(16*p.diss l)
  have hr : 0 < R := by dsimp [R]; positivity
  have le : R ≤ l := (div_le_iff₀ (by positivity)).mpr (by linarith only [h])
  have eq : R * (16 * p.diss l) = |p.k 0| ^ 4 := div_mul_cancel₀ _ (by positivity)
  have b := p.local_mass hr le (by linarith only [eq])
  calc
    _ = (R * |p.k 0|^2) * (16 * p.diss l) := by
      rw [mul_right_comm,eq]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 16 * p.diss l)).trans_eq (by ring)

end Jet

end

end MigrationGeometry.Stress
