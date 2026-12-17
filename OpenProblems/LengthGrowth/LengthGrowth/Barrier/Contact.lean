import LengthGrowth.Barrier.Metric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp

/-! First contact, including clocks with zero speed at the two endpoints. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-- Strict inward velocity is needed only at interior contacts. In particular
no adverse hypothesis is made about zeros of the speed of the clock. -/
theorem inward {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (ha : f a < 0)
    (drop : ∀ t ∈ Ioo a b, f t = 0 → ∃ v, HasDerivAt f v t ∧ v < 0)
    {s : ℝ} (hs : s ∈ Icc a b) : f s ≤ 0 := by
  by_contra! h
  obtain ⟨x,hx,h₀⟩ := intermediate_value_Ioo hs.1 hf.continuousOn
    (show (0:ℝ) ∈ Ioo (f a) (f s) from ⟨ha,h⟩)
  let K := Icc a x ∩ {u | f u = 0}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨t,⟨⟨ht,tx⟩,he⟩,hm⟩ := hK.exists_isMinOn
    ⟨x,⟨hx.1.le,le_rfl⟩,h₀⟩ continuous_id.continuousOn
  change f t = 0 at he
  have at' : a < t := ht.lt_of_ne (fun u => ha.ne (u.symm ▸ he))
  obtain ⟨v,hv,vn⟩ := drop t ⟨at',tx.trans_lt (hx.2.trans_le hs.2)⟩ he
  have dn := (hv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually (gt_mem_nhds vn)
  obtain ⟨y,yn,hy⟩ := (dn.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT at'))).exists
  change slope f t y < 0 at yn
  rw [slope_def_field,he,sub_zero] at yn
  have py : 0 < f y := by simpa using (div_lt_iff_of_neg (sub_neg.mpr hy.2)).mp yn
  obtain ⟨z,hz,hz₀⟩ := intermediate_value_Ioo hy.1.le hf.continuousOn
    (show (0:ℝ) ∈ Ioo (f a) (f y) from ⟨ha,py⟩)
  have zt := hz.2.trans hy.2
  exact zt.not_ge (hm (show z ∈ K from ⟨⟨hz.1.le,zt.le.trans tx⟩,hz₀⟩))

end

section

open Real
def shot : ℝ := 3/10^8
theorem shot_pos : 0 < shot := by norm_num [shot]
theorem tol_pos : 0 < tol := by norm_num [tol]

theorem draw_first (xs : List ℤ) : draw xs 0 = (first xs:ℝ)/grid := by
  rw [draw,(ends xs 0).1,first]

theorem draw_last (xs : List ℤ) : draw xs π = (last xs:ℝ)/grid := by
  rw [draw,(ends xs 0).2,last]

theorem draw_continuous (xs : List ℤ) : Continuous (draw xs) :=
  continuous_iff_continuousAt.mpr fun t => (draw_deriv xs t).continuousAt

theorem squareSum_nn (v : Lines) (t : ℝ) : 0 ≤ squareSum v t := by
  unfold squareSum sq4
  positivity

structure Sound (y v w : Lines) (r : List ℤ)  : Prop extends Checked y v w r where
  start : 0 < first r
  stop : last r * 10^9 < grid

variable {y v w : Lines} {r : List ℤ}

theorem Sound.initial (h : Sound y v w r) : 0 < draw r 0 := by
  rw [draw_first]
  exact div_pos (by exact_mod_cast h.start) (by exact_mod_cast grid_pos)

theorem Sound.terminal (h : Sound y v w r) : draw r π < 1/10^9 := by
  rw [draw_last,div_lt_div_iff₀ (by exact_mod_cast grid_pos) (by norm_num),one_mul]
  exact_mod_cast h.stop

theorem Sound.positive_rate (h : Sound y v w r) {t : ℝ}
    (h₀ : 0 ≤ draw r t) : 0 < rise r t := by
  have g := add_nonneg (squareSum_nn v t) (squareSum_nn w t)
  have p : 4/10^24 ≤ reserve (draw y.k t) (draw y.f t) (draw y.g t)
      (draw r t) (squareSum v t+squareSum w t) := by
    unfold reserve cost
    exact le_add_of_nonneg_left (by positivity)
  have b := mul_le_mul (factor_lo t) p (by norm_num) (by linarith only [factor_lo t])
  have d := (abs_le.mp (h.rate t)).1
  unfold tol at d
  linarith only [b,d]

theorem Sound.nonneg (h : Sound y v w r) {s : ℝ} (hs : s ∈ Icc 0 π) :
    0 ≤ draw r s := by
  have e := inward (draw_continuous r).neg (show -draw r 0 < 0 by exact neg_neg_of_pos h.initial)
    (fun t ht he => by
      change -draw r t = 0 at he
      exact ⟨_,(draw_deriv r t).neg,neg_neg_of_pos (mul_pos (drift_pos ht)
        (h.positive_rate (neg_eq_zero.mp he).ge))⟩) hs
  exact neg_nonpos.mp e

theorem Sound.bounds (h : Sound y v w r) {s : ℝ} (hs : s ∈ Icc 0 π) :
    0 < draw r s ∧ draw r s ≤ 1/10^9 := by
  have mono : MonotoneOn (draw r) (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (draw_continuous r).continuousOn
      (fun u _ => (draw_deriv r u).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(draw_deriv r t).deriv]
    exact (mul_pos (drift_pos ht) (h.positive_rate (h.nonneg (Ioo_subset_Icc_self ht)))).le
  exact ⟨h.initial.trans_le (mono (left_mem_Icc.mpr pi_pos.le) hs hs.1),
    (mono hs (right_mem_Icc.mpr pi_pos.le) hs.2).trans h.terminal.le⟩

end

section

open Real

def spread (v w : Lines) (t : ℝ) := √(2*(squareSum v t+squareSum w t))
def tube (v w : Lines) (r : List ℤ) (t : ℝ) := shot*spread v w t + draw r t

theorem spread_nn (v w : Lines) (t : ℝ) : 0 ≤ spread v w t := sqrt_nonneg _

theorem spread_sq (v w : Lines) (t : ℝ) :
    spread v w t ^ 2 = 2*(squareSum v t+squareSum w t) :=
  sq_sqrt (mul_nonneg (by norm_num) (add_nonneg (squareSum_nn ..) (squareSum_nn ..)))

theorem Bounded.mass {v : Lines} (h : Bounded v) (t : ℝ) : squareSum v t ≤ 256 := by
  have f {xs : List ℤ} (b : Light xs) : draw xs t^2 ≤ 8^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_pos (show (0:ℝ)<8 by norm_num)] using b.bound t)
  unfold squareSum sq4
  linarith only [f h.1,f h.2.1,f h.2.2.1,f h.2.2.2.1]

variable {y v w : Lines} {r : List ℤ}

theorem Sound.tube_size (h : Sound y v w r) {t : ℝ} (ht : t ∈ Icc 0 π) :
    0 ≤ tube v w r t ∧ tube v w r t ≤ 1/10 := by
  have a : spread v w t ≤ 32 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [spread_sq]
    linarith only [h.left.mass t,h.right.mass t]
  unfold tube
  refine ⟨add_nonneg (mul_nonneg shot_pos.le (spread_nn ..)) (h.nonneg ht),?_⟩
  unfold shot
  linarith only [a,(h.bounds ht).2]

/-- This pointwise inequality is the only comparison with the scalar
polynomial. Its slack pays for both the quadratic error and the residuals. -/
theorem margin {k f g l S X R P : ℝ} (hl : 4 ≤ l) (hs : 0 ≤ S)
    (hx : X^2 = 2*S) (hr : 0 ≤ R) (hu : R ≤ 1/10^9)
    (h : |P - l * reserve k f g R S| ≤ tol) :
    l * cost k f g * R + 8 * (3/2*tol + l*25*(shot*X+R)^2) < P := by
  have hr' : 400*R^2 ≤ R/1000 := by
    nlinarith only [hr,mul_nonneg (sub_nonneg.mpr hu) hr]
  have sq : (shot*X+R)^2 ≤ 4*shot^2*S+2*R^2 := by
    linear_combination sq_nonneg (shot*X-R) + 2*shot^2*hx
  have q : 200*(shot*X+R)^2 ≤ 1024*shot^2*S + R/1000 := by
    linarith only [sq,hr',mul_nonneg (sq_nonneg shot) hs]
  have a := mul_le_mul_of_nonneg_left q (by linarith only [hl] : 0 ≤ l)
  have p := (abs_le.mp h).1
  unfold reserve at p
  unfold tol at p ⊢
  unfold shot at a ⊢
  linarith only [p,a,hl]

theorem Sound.slack (h : Sound y v w r) {t : ℝ} (ht : t ∈ Icc 0 π) :
    factor t * cost (draw y.k t) (draw y.f t) (draw y.g t) * draw r t +
      8 * (3/2*tol + factor t*25*(tube v w r t)^2) < rise r t :=
  margin (factor_lo t) (add_nonneg (squareSum_nn ..) (squareSum_nn ..))
    (spread_sq ..) (h.nonneg ht) (h.bounds ht).2 (h.rate t)

end

section

open Real
/-- A template for a scaled error. The comparison uses no time step,
no subdivision and no exponential estimate. -/
theorem scalar_comparison {α β : ℝ} {e : ℝ → FourVec} {R : ℝ → ℝ}
    (he : Continuous e) (hR : Continuous R)
    (hi : energy (e α) < R α ^ 2)
    (edge : ∀ t ∈ Ioo α β, energy (e t) = R t^2 →
      ∃ v w, HasDerivAt e v t ∧ HasDerivAt R w t ∧ pairing (e t) v < R t * w)
    {s : ℝ} (hs : s ∈ Icc α β) : energy (e s) ≤ R s^2 := by
  have ec : Continuous (fun t => energy (e t)) := by
    unfold energy sq4
    fun_prop
  apply sub_nonpos.mp
  apply inward (ec.sub (hR.pow 2)) (sub_neg.mpr hi) _ hs
  intro t ht h
  obtain ⟨v,w,hv,hw,p⟩ := edge t ht (sub_eq_zero.mp h)
  exact ⟨_,(energy_derivative hv).sub (hw.pow 2),by norm_num; linarith only [p]⟩

theorem pair_action (e z : FourVec) (d l k f g : ℝ) :
    pairing e (d • (l • action k f g e + z)) =
    d * (l * pairing e (action k f g e) + pairing e z) := by
  simp only [pairing, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Only the linear part of the error equation pays a growth rate.
The second summand can be an arbitrary continuous or discontinuous
forcing that respects the stated bound at contact. -/
theorem at_edge (e z : FourVec) {d l k f g P R γ H : ℝ}
    (hd : 0 < d) (hl : 0 ≤ l) (hr : 0 < R) (hp : 0 < γ)
    (he : energy e = (γ*R)^2) (hz : ‖z‖ ≤ γ*H)
    (h : l * cost k f g * R + 8*H < P) :
    pairing e (d • (l • action k f g e + z)) < γ*R * (γ*(d*P)) := by
  have em := linear_cost k f g e
  rw [he] at em
  have ef := forcing_bound e z he.le (mul_pos hp hr).le
  have a := mul_le_mul_of_nonneg_left em hl
  have b := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 8*(γ*R))
  have c := mul_lt_mul_of_pos_left h (by positivity : 0 < γ^2*R)
  rw [pair_action, show γ*R * (γ*(d*P)) = d*(γ^2*R*P) by ring]
  exact mul_lt_mul_of_pos_left (by linarith only [a,b,c,ef]) hd

def A (y : Lines) (t : ℝ) := action (draw y.k t) (draw y.f t) (draw y.g t)
def allowance (v w : Lines) (r : List ℤ) (t : ℝ) :=
  3/2*tol + factor t*25*(tube v w r t)^2

variable {y v w : Lines} {r : List ℤ}

/-- The same comparison works for one trajectory and for divided differences.
In particular it does not lose a small factor in the base residual. -/
theorem Sound.control (h : Sound y v w r) {γ : ℝ} (hp : 0 < γ)
    {e : ℝ → FourVec} (he : Continuous e) (hi : e 0 = 0)
    (contact : ∀ t ∈ Ioo 0 π, energy (e t) = (γ * draw r t)^2 →
      ∃ z : FourVec, HasDerivAt e (drift t • (factor t • A y t (e t) + z)) t ∧
          ‖z‖ ≤ γ * allowance v w r t)
    {s : ℝ} (hs : s ∈ Icc 0 π) : ‖e s‖ ≤ γ * draw r s := by
  apply norm_bound _ (mul_pos hp (h.bounds hs).1).le
  refine scalar_comparison he (continuous_const.mul (draw_continuous r)) ?_ ?_ hs
  · change energy (e 0) < (γ * draw r 0)^2
    rw [hi]
    have a : energy 0 = 0 := by simp [energy,sq4]
    rw [a]
    exact pow_pos (mul_pos hp h.initial) _
  · intro t ht eq
    have hit := Ioo_subset_Icc_self ht
    obtain ⟨z,d,p⟩ := contact t ht eq
    exact ⟨_,_,d,(draw_deriv r t).const_mul γ,
      at_edge _ _ (drift_pos ht) (by linarith only [factor_lo t] : 0 ≤ factor t)
        (h.bounds hit).1 hp eq p (h.slack hit)⟩

end

end LengthGrowth.Barrier
