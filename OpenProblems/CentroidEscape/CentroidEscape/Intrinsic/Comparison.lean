import CentroidEscape.Intrinsic.Metric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp

/-! A single integrated comparison estimate on the full interval. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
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

def shot : ℝ := 1/10^16
def forceTol : ℝ := 2/10^27
def tube : ℝ := 32*shot

theorem shot_pos : 0 < shot := by norm_num [shot]
theorem factor_pos : 0 < factor := by norm_num [factor]
theorem forceTol_pos : 0 < forceTol := by norm_num [forceTol]
theorem tube_pos : 0 < tube := mul_pos (by norm_num) shot_pos

structure Main (y : Lines) : Prop where
  size : Bounded y
  state : Principal y
  mean : MeanSmall y

structure Column (y v : Lines) : Prop where
  size : Bounded v
  response : Response y v

structure Family where
  y : Lines
  a : Lines
  b : Lines
  c : Lines

structure Sound (s : Family) : Prop where
  main : Main s.y
  left : Column s.y s.a
  mid : Column s.y s.b
  right : Column s.y s.c

def radius (y : Lines) (t : ℝ) := (1+t)/10^25 * exp (exponent y t)
def speedBound (y : Lines) (t : ℝ) :=
  rate y t * radius y t + 1/10^25 * exp (exponent y t)

theorem radius_deriv (y : Lines) (t : ℝ) : HasDerivAt (radius y) (speedBound y t) t := by
  apply ((((hasDerivAt_id' t).const_add 1).div_const (10^25)).mul
    (exponent_deriv y t).exp).congr_deriv
  unfold speedBound radius
  ring

theorem radius_continuous (y : Lines) : Continuous (radius y) :=
  continuous_iff_continuousAt.mpr fun t => (radius_deriv y t).continuousAt

theorem radius_pos (y : Lines) {t : ℝ} (ht : 0 ≤ t) : 0 < radius y t := by
  unfold radius
  positivity

variable {y : Lines}

theorem Main.small (h : Main y) {t : ℝ} (ht : t ∈ Icc 0 π) : radius y t ≤ shot/50 := by
  have m := (exp_le_exp.mpr (exponent_range h.size h.mean ht).2).trans exp_bound
  have a : (1+t)/10^25 ≤ 5/10^25 := by linarith only [pi_lt_d2,ht.2]
  exact (mul_le_mul a m (exp_pos _).le (by norm_num)).trans (by norm_num [shot])

theorem local_rate (y : Lines) (t : ℝ) :
    drift t*factor*cost (draw y.k t) (draw y.f t) (draw y.g t) ≤ rate y t := by
  have a := mul_le_mul_of_nonneg_right (drift_hi t) (strength_nonneg y t)
  unfold strength at a
  unfold rate strength cost factor
  linarith only [a]

theorem Main.inward_margin (h : Main y) {t : ℝ} (ht : t ∈ Icc 0 π) :
    drift t * (factor * cost (draw y.k t) (draw y.f t) (draw y.g t) * radius y t +
      13 * forceTol) < speedBound y t := by
  have e : 1 ≤ exp (exponent y t) := one_le_exp_iff.mpr (exponent_range h.size h.mean ht).1
  have a := mul_le_mul_of_nonneg_right (local_rate y t) (radius_pos y ht.1).le
  unfold speedBound forceTol
  linarith only [a,e,drift_hi t]

end

section

open Real
/-- A template for a scaled error. The comparison uses no time step,
no subdivision and no bound for the whole Jacobian. -/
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
    (h : d * (l * cost k f g * R + 13*H) < P) :
    pairing e (d • (l • action k f g e + z)) < γ*R * (γ*P) := by
  have em := linear_cost k f g e
  rw [he] at em
  have ef := forcing_bound e z he.le (mul_pos hp hr).le
  have a := mul_le_mul_of_nonneg_left em hl
  have b := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 13*(γ*R))
  have c := mul_lt_mul_of_pos_left h (by positivity : 0 < γ^2*R)
  rw [pair_action]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add a (ef.trans b)) hd.le)
  linarith only [c]

def A (y : Lines) (t : ℝ) := action (draw y.k t) (draw y.f t) (draw y.g t)
variable {y : Lines}

/-- The same comparison works for one trajectory and for divided differences.
In particular it does not lose a small factor in the base residual. -/
theorem Main.control (h : Main y) {γ : ℝ} (hp : 0 < γ)
    {e : ℝ → FourVec} (he : Continuous e) (hi : e 0 = 0)
    (contact : ∀ t ∈ Ioo 0 π, energy (e t) = (γ * radius y t)^2 →
      ∃ z : FourVec, HasDerivAt e (drift t • (factor • A y t (e t) + z)) t ∧
          ‖z‖ ≤ γ * forceTol)
    {s : ℝ} (hs : s ∈ Icc 0 π) : ‖e s‖ ≤ γ * radius y s := by
  apply norm_bound _ (mul_pos hp (radius_pos y hs.1)).le
  refine scalar_comparison he (continuous_const.mul (radius_continuous y)) ?_ ?_ hs
  · change energy (e 0) < (γ * radius y 0)^2
    rw [hi]
    have a : energy 0 = 0 := by simp [energy,sq4]
    rw [a]
    exact pow_pos (mul_pos hp (radius_pos y le_rfl)) _
  · intro t ht eq
    have hit := Ioo_subset_Icc_self ht
    obtain ⟨z,d,p⟩ := contact t ht eq
    exact ⟨_,_,d,(radius_deriv y t).const_mul γ,
      at_edge _ _ (drift_pos ht) factor_pos.le
        (radius_pos y hit.1) hp eq p (h.inward_margin hit)⟩

end

end CentroidEscape.Intrinsic
