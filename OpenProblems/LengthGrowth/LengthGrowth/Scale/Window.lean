import LengthGrowth.Scale.Scaling

/-! An abstract unit window gives energy decay and a bound at every radius. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Density (V : Type*) := Arc V → ℝ → ℝ

namespace Motion
variable (m : Motion V)

def Ecut (a : ℝ) := portions a m.L m.e m.e
def Dcut (a : ℝ) := portions a m.L m.e m.d
def total (I : Density V) (t : ℝ) := ∫ x in (0:ℝ)..m.L t, I (m.p t) x
def book (I : Density V) (t R : ℝ) :=
  (∫ x in (0:ℝ)..m.L t/(R/2), I ((m.p t).zoom (R/2)) x) / (R/2)

theorem clock (r t : ℝ) (hr : 0 < r) : (m.zoom r).p (t/r^4) = (m.p t).zoom r := by
  simp only [zoom,mul_div_cancel₀ _ (pow_pos hr 4).ne']
theorem clockL (r t : ℝ) (hr : 0 < r) : (m.zoom r).L (t/r^4) = m.L t / r := by
  simp only [zoom,mul_div_cancel₀ _ (pow_pos hr 4).ne']

theorem book_eq (I : Density V) {r : ℝ} (hr : 0 < r) :
    (fun t => m.book I t (2*r)) = fun t => (m.zoom r).total I (t/r^4) / r := by
  funext t
  rw [book,total,m.clock _ _ hr,m.clockL _ _ hr,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Motion

/-- A single window suffices. The density is tested on the arclength
lift, so the length of the curve need not exceed the window. -/
structure Window (δ ε M : ℝ) (I : Density V) : Prop where
  small : 16*δ ≤ 1
  threshold : 0 < ε
  bands : ε ≤ δ
  cost : 0 ≤ M
  cont : ∀ {m : Motion V} {S : ℝ}, Flow m S → Joint (fun t => I (m.p t))
  lower : ∀ {p : Arc V} {L : ℝ}, Curve p L → ∀ x, Test δ ε M p.e p.e 1 x (I p x)
  off : ∀ {p : Arc V} {L : ℝ}, Curve p L → ∀ x, δ ≤ load p.e 1 x → I p x = 0
  rate : ∀ {m : Motion V} {S t : ℝ}, Flow m S → t ∈ Ioo 0 S →
    ∃ w : ℝ → ℝ, Continuous w ∧
    HasDerivAt (m.total I) (-(∫ x in (0:ℝ)..m.L t, w x)) t ∧
    ∀ x, Test δ ε M (m.p t).e (m.p t).d 1 x (w x)

theorem clock_back {t S r : ℝ} (hr : 0 < r) (ht : t ∈ Ioo 0 S) :
    t/r^4 ∈ Ioo 0 (S/r^4) :=
  ⟨div_pos ht.1 (by positivity), div_lt_div_of_pos_right ht.2 (by positivity)⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem c_total {m : Motion V} {I : Density V} (cl : Continuous m.L)
    (h : Joint (fun t => I (m.p t))) : Continuous (m.total I) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun t => I (m.p t)) h cl

namespace Window
variable [CompleteSpace V] {m : Motion V} {S a b δ ε M : ℝ} {I : Density V}
    (h : Window δ ε M I) (f : Flow m S)
include h f

theorem initial {R : ℝ} (hr : 4*m.L 0 ≤ R) : m.book I 0 R = 0 := by
  have j := f.t0
  have r0 : 0 < R/2 := by linarith only [j.pos,hr]
  have ge : 2*m.L 0 ≤ R/2 := by linarith only [hr]
  have bnd := (j.bending.trans (mul_le_mul_of_nonneg_right ge j.energy_pos.le))
  apply div_eq_zero_iff.mpr
  left
  refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_) (by simp)
  intro x _
  apply h.off (j.zoom r0)
  rw [Arc.zoom_load]
  have i := initial_large j.ce (m.p 0).en j.pe j.pos ge (R/2*x)
  unfold Arc.energy at bnd
  linarith only [h.small,bnd,i]

omit [CompleteSpace V] in
theorem cb {r : ℝ} (hr : 0 < r) : Continuous (fun t => m.book I t (2*r)) := by
  rw [m.book_eq I hr]
  exact ((c_total (I:=I) (f.zoom hr).cl (h.cont (f.zoom hr))).comp
    (continuous_id.div_const _)).div_const _

end Window

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Window
variable {m : Motion V} {S a b δ ε M : ℝ} {I : Density V}
    (h : Window δ ε M I) (f : Flow m S) (q : Choice a b δ ε)
include h f q

theorem credit {t r : ℝ} (ht : t ∈ Icc 0 S) (hr : 0 < r) :
    0 ≤ m.book I t (2*r) + expense b (2*M) (2*r) (m.Ecut a t) := by
  have k := (f.slice t ht).zoom hr
  have ci : Continuous (I ((m.p t).zoom r)) := by
    rw [← m.clock r t hr]
    exact right (h.cont (f.zoom hr)) _
  have j := q.payment k.ce ((m.p t).zoom r).en one_pos k.ce ((m.p t).zoom r).en h.cost k.pos.le k.pe k.pe ci (h.lower k)
  rw [expense_scaled ((m.p t).zoom_pe hr (m.L t) a),mul_one,mul_comm r (2:ℝ)] at j
  rw [Motion.book,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (mul_nonneg_iff_of_pos_left hr).mp
  rw [mul_add,mul_div_cancel₀ _ hr.ne']
  exact j

theorem debit {t r : ℝ} (ht : t ∈ Ioo 0 S) (hr : 0 < r) :
    ∃ z : ℝ, HasDerivAt (fun s => m.book I s (2*r)) z t ∧
      z ≤ expense b (2*M) (2*r) (m.Dcut a t) := by
  have ct := clock_back hr ht
  have k := (f.active ht).zoom hr
  obtain ⟨w,cw,d,g⟩ := h.rate (f.zoom hr) ct
  have e := m.clock r t hr
  have l := m.clockL r t hr
  rw [e] at g
  rw [l] at d
  have j := q.payment k.ce ((m.p t).zoom r).en one_pos k.cd ((m.p t).zoom r).dn h.cost k.pos.le k.pe k.pd cw g
  rw [expense_scaled ((m.p t).zoom_pd hr (m.L t) a),mul_one,mul_comm r (2:ℝ)] at j
  rw [m.book_eq I hr]
  have c := (d.comp t ((hasDerivAt_id' t).div_const (r^4))).div_const r
  refine ⟨_,c,?_⟩
  change _ ≤ expense b (2*M) (2*r) (portion (m.L t) a (m.p t).e (m.p t).d)
  apply (mul_le_mul_iff_right₀ (pow_pos hr 5)).mp
  rw [show r^5*((-(∫ x in (0:ℝ)..m.L t/r, w x) * (1/r^4))/r) =
    -(∫ x in (0:ℝ)..m.L t/r, w x) by field_simp]
  linarith only [j]

end Window

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Window
variable {m : Motion V} {S a b δ ε M : ℝ} {I : Density V}
    (h : Window δ ε M I) (f : Flow m S) (q : Choice a b δ ε)
include h f q

variable [CompleteSpace V]

theorem comparison :
    Comparison b (2*M) (4*m.L 0) (m.E 0) S (m.Ecut a) (m.Dcut a) (m.book I) := by
  have lp : ∀ t ∈ Icc 0 S, 0 ≤ m.L t := fun t ht => (f.slice t ht).pos.le
  have pos : 0 < 4*m.L 0 := mul_pos (by norm_num) f.t0.pos
  refine ⟨pos,f.t0.energy_pos.le,joint_portions f.cl f.ce f.ce a,
      joint_portions f.cl f.ce f.cd a,?_,?_,?_,fun R hr => (h.initial f hr).le,?_,?_,?_⟩
  · exact fun t ht R _ => portion_nn (lp t ht) q.a0 (m.p t).en R
  · exact fun t ht R _ => portion_nn (lp t ht) q.a0 (m.p t).dn R
  · exact fun t ht R _ => account_cap q.a0 f.cl f.ce f.cd lp (fun s _ => (m.p s).en)
      (fun s _ => (m.p s).dn) ht (f.total ht).le R
  · intro R hr
    have l := h.cb f (half_pos (pos.trans_le hr))
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l
    exact l.continuousOn
  · intro t ht R hr
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      h.credit f q ht (half_pos (pos.trans_le hr))
  · intro t ht R hr
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      h.debit f q ht (half_pos (pos.trans_le hr))

variable {p : ℝ} (hp : 0 < p) (sm : 4*p < 1) (good : 2*M*Scale.cost b p < 1+2*M)
include hp sm good

theorem leakage {t r : ℝ} (ht : t ∈ Icc 0 S) (hr : 0 ≤ r) :
    r^p * account (m.Ecut a) (m.Dcut a) t r ≤ (4*m.L 0)^p * m.E 0 :=
  (h.comparison f q).power q.b0 (by linarith only [q.b1]) (by linarith only [h.cost])
    hp sm good ht hr

theorem decay :
    m.E S ≤ ((((4*m.L 0)^p*m.E 0/(√a)^p)^(6/p)*512)/((6/p-2)*S)) ^ (6/p-2)⁻¹ := by
  have sa := sqrt_pos_of_pos q.a0
  apply (h.comparison f q).decay q.b0 (by linarith only [q.b1]) (by linarith only [h.cost])
    hp sm good f.dur f.t0.energy_pos sa (by norm_num) f.cE
    (fun t ht => (f.slice t ht).energy_pos) f.dissipation
  intro t ht
  have j := f.active ht
  obtain ⟨u,up,bd,top⟩ := j.peak
  refine ⟨u,up,bd,small_full j.ce q.a0 (div_pos sa up).le top ?_⟩
  rw [div_mul_cancel₀ _ up.ne',sq_sqrt q.a0.le]

end Window

end

end LengthGrowth.Scale
