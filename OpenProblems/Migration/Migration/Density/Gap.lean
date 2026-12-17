import Migration.Density.Chord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Stability of simplicity and a gap relative to the initial length. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-- The position estimate excludes contacts outside a fixed microscopic interval. -/
theorem coarse_bound {Y X : ℝ → ℂ} {m P b n C : ℝ}
    (mb : 0<m) (bb : 0<b) (hn : 0<n) (hy : Chord Y m (P/2))
    (approx : ∀ x, ‖X x - ((n*b:ℝ):ℂ) * Y (x/n)‖ ≤ C)
    {x h : ℝ} (hh : 0<h) (hs : h≤n*P/2) (eq : X (x+h)=X x) :
    h≤(2*C+1)/(b*m) := by
  have p : h/n ≤ P/2 := (div_le_iff₀ hn).mpr (by linarith)
  have c := hy (x/n) (h/n) (div_pos hh hn) p
  have r := norm_sub_le (X x - ((n*b:ℝ):ℂ)*Y (x/n))
    (X (x+h) - ((n*b:ℝ):ℂ)*Y ((x+h)/n))
  have e := r.trans (add_le_add (approx x) (approx (x+h)))
  rw [eq,sub_sub_sub_cancel_left,add_div,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hn bb)] at e
  have b1 := (mul_le_mul_of_nonneg_left c (mul_pos hn bb).le).trans e
  have aux : n*b*(m*(h/n))=h*(b*m) := by field_simp
  rw [aux] at b1
  exact (le_div_iff₀ (mul_pos bb mb)).mpr (by linarith)

/-- A small derivative error on one block excludes even a short contact. -/
theorem micro_bound {X F DX DF Z : ℝ → ℂ} {n D d r q γ : ℝ}
    (hn : 0<n) (hq : 0<q)
    (dX : ∀ x, HasDerivAt X (DX x) x)
    (dF : ∀ x, HasDerivAt F (DF x) x)
    (unit : ∀ x, ‖DF x‖=1) (ch : Chord F q D)
    (reg : ∀ x, r≤‖Z x‖)
    (err : ∀ x, ‖DX x-Z (x/n)*DF x‖ ≤ γ)
    (modulus : ∀ x y, |x-y|≤D/n → ‖Z x-Z y‖≤d)
    {x h : ℝ} (hh : 0<h) (hd : h≤D) :
    (r*q-γ-d)*h ≤ ‖X (x+h)-X x‖ := by
  have a (u : ℝ) (hu : u ∈ Icc x (x+h)) : ‖DX u - Z (x/n)*DF u‖ ≤ γ+d := by
    have close : |u/n-x/n| ≤ D/n := by
      rw [← sub_div,abs_div,abs_of_pos hn]
      exact div_le_div_of_nonneg_right (by rw [abs_le];constructor <;> linarith [hu.1,hu.2]) hn.le
    have m := norm_sub_le (DX u - Z (u/n)*DF u) ((Z (x/n)-Z (u/n))*DF u)
    rw [show DX u - Z (u/n)*DF u - (Z (x/n)-Z (u/n))*DF u = DX u-Z (x/n)*DF u by ring,
      norm_mul,unit,mul_one,norm_sub_rev (Z (x/n))] at m
    exact m.trans (add_le_add (err u) (modulus _ _ close))
  have r1 := chord_freeze hh dX dF a
  have r2 := mul_le_mul (reg (x/n)) (ch x h hh hd) (mul_pos hq hh).le (norm_nonneg _)
  linarith

end

section

/-- The large-scale curve, given by a periodic lift with no coincidences
on shorter arcs. -/
structure Macro where
  P : ℝ
  pos : 0 < P
  Y : ℝ → ℂ
  Z : ℝ → ℂ
  tangent : ∀ x, HasDerivAt Y (Z x) x
  cont : Continuous Z
  per : Function.Periodic Y P
  perZ : Function.Periodic Z P
  reg : ∀ x, Z x ≠ 0
  simple : ShortSimple Y P

/-- A unit-speed wave whose projection advances strictly over a cell.
The real part may have a zero derivative at isolated points. -/
structure Carrier where
  P : ℝ
  pos : 0 < P
  F : ℝ → ℂ
  T : ℝ → ℂ
  tangent : ∀ x, HasDerivAt F (T x) x
  cont : Continuous T
  per : Function.Periodic T P
  arc : ∀ x, ‖T x‖=1
  step : ℂ
  drift : ∀ x, F (x+P) = F x + step
  advance : StrictMono fun x => (F x).re

/-- A bounded positional error, together with a sufficiently small tangent
error relative to a carrier, preserves initial simplicity. The tolerance
and threshold are chosen before the long curve. -/
theorem embedded_carrier (y : Macro) (w : Carrier) {b C : ℝ} (hb : 0 < b) (hc : 0 ≤ C) :
    ∃ ε N : ℝ, 0<ε ∧ 0<N ∧
    ∀ n : ℝ, N<n → ∀ X DX : ℝ → ℂ,
    (∀ x, HasDerivAt X (DX x) x) →
    (∀ x, ‖X x - ((n*b:ℝ):ℂ) * y.Y (x/n)‖ ≤ C) →
    (∀ x, ‖DX x - y.Z (x/n)*w.T x‖ ≤ ε) →
    ShortSimple X (n*y.P) ∧ (∀ x, DX x ≠ 0) := by
  obtain ⟨m,hm,ch⟩ := chord_loop y.pos y.tangent y.cont y.perZ y.reg y.per y.simple
  obtain ⟨r,hr,reg⟩ := Circle.min_speed y.pos y.perZ y.cont y.reg
  let D := (2*C+1)/(b*m)
  have hd : 0 < D := by unfold D;positivity
  have wr (x : ℝ) : w.T x ≠ 0 := norm_pos_iff.mp (by rw [w.arc]; exact one_pos)
  obtain ⟨q,hq,cq⟩ := chord_line w.pos hd w.tangent w.cont w.per wr w.drift w.advance
  let ε := min (r*q/3) (r/2)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuous_iff.mp
    (Circle.uniform y.pos y.perZ y.cont) ε he
  refine ⟨ε,D/δ,he,div_pos hd hδ,?_⟩
  intro n hn X DX dX pos tang
  have hn0 := lt_trans (div_pos hd hδ) hn
  have de : D/n < δ := (div_lt_iff₀ hn0).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  have modu (x v : ℝ) (h : |x-v|≤D/n) : ‖y.Z x-y.Z v‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (u (by rw [Real.dist_eq]; exact lt_of_le_of_lt h de)).le
  constructor
  · intro x h h1 h2 eq
    have lo := coarse_bound hm hb hn0 ch pos h1 h2 eq
    have hi := micro_bound (x := x) hn0 hq dX w.tangent w.arc cq reg tang modu h1 lo
    rw [eq,sub_self,norm_zero] at hi
    have a : 0<r*q-ε-ε := by linarith [show ε ≤ r*q/3 from min_le_left _ _,mul_pos hr hq]
    exact (mul_pos a h1).not_ge hi
  · intro x hx
    have hi := tang x
    rw [hx,zero_sub,norm_neg,norm_mul,w.arc,mul_one] at hi
    linarith [reg (x/n),show ε ≤ r/2 from min_le_right _ _]

end

section

open MeasureTheory

/-- Length of a parametrized curve, from its actual velocity in space. -/
def arc (f : ℝ → ℂ) (P : ℝ) : ℝ := ∫ x in (0:ℝ)..P, ‖deriv f x‖

theorem arc_eq {P : ℝ} {f u : ℝ → ℂ} (d : ∀ x, HasDerivAt f (u x) x) :
    arc f P = ∫ x in (0:ℝ)..P, ‖u x‖ := by
  have e : deriv f=u := funext fun x => (d x).deriv
  rw [arc,e]

theorem arc_pos {P : ℝ} (hp : 0<P) {f u : ℝ → ℂ}
    (d : ∀ x, HasDerivAt f (u x) x) (cont : Continuous u) (reg : ∀ x, u x ≠ 0) :
    0 < arc f P := by
  rw [arc_eq d]
  exact intervalIntegral.integral_pos hp cont.norm.continuousOn
    (fun _ _ => norm_nonneg _) ⟨0,left_mem_Icc.mpr hp.le,norm_pos_iff.mpr (reg 0)⟩

/-- No uniform control of the curvature is needed. -/
theorem length_transfer (y : Macro) (w : Carrier) {ε n : ℝ} (hn : 0<n)
    {X DX : ℝ → ℂ} (dX : ∀ x, HasDerivAt X (DX x) x) (cont : Continuous DX)
    (err : ∀ x, ‖DX x - y.Z (x/n)*w.T x‖ ≤ ε) :
    arc X (n*y.P) ≤ n * (arc y.Y y.P + y.P * ε) := by
  have c : Continuous (fun x => ‖y.Z (x/n)‖) :=
    (y.cont.comp (continuous_id'.div_const n)).norm
  have r (x : ℝ) : ‖DX x‖ ≤ ‖y.Z (x/n)‖ + ε := by
    have h := (norm_sub_norm_le _ _).trans (err x)
    rw [norm_mul,w.arc,mul_one] at h
    linarith
  rw [arc_eq dX,arc_eq y.tangent]
  apply le_trans (intervalIntegral.integral_mono_on (mul_pos hn y.pos).le
    (cont.norm.intervalIntegrable ..)
    ((c.add continuous_const).intervalIntegrable ..) (fun x _ => r x))
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (c.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const]
  have ds := intervalIntegral.integral_comp_div (a := 0) (b := n*y.P)
    (fun a => ‖y.Z a‖) hn.ne'
  simp only [zero_div,mul_div_cancel_left₀ _ hn.ne',smul_eq_mul] at ds
  rw [ds,sub_zero,smul_eq_mul]
  exact le_of_eq (by ring)

/-- The strict gap is measured in units of the length of the first slice.
All parameter pairs are tested, even when the final slice is immersed. -/
def Crosses (X Z : ℝ → ℂ) (P B : ℝ) : Prop :=
  ∀ x z, (X x).im + B * arc X P < (Z z).im

end

section

/-- Quantitative stability of a separated pair under oscillatory approximation.
The last curve can have arbitrary parametrization. -/
theorem gap_transfer (y : Macro) (w : Carrier) {b C B H : ℝ}
    (hb : 0 < b) (hc : 0 ≤ C) (hB : 0 < B)
    (margin : B * arc y.Y y.P < b*H) :
    ∃ ε N : ℝ, 0<ε ∧ 0<N ∧
    ∀ n : ℝ, N<n → ∀ X DX Z : ℝ → ℂ,
    (∀ x, HasDerivAt X (DX x) x) → Continuous DX →
    (∀ x, ‖X x - ((n*b:ℝ):ℂ) * y.Y (x/n)‖ ≤ C) →
    (∀ x, ‖DX x - y.Z (x/n)*w.T x‖ ≤ ε) →
    (∀ x z, n*b*((y.Y x).im+H-ε) ≤ (Z z).im) →
    ShortSimple X (n*y.P) ∧ (∀ x, DX x ≠ 0) ∧
      0 < arc X (n*y.P) ∧ Crosses X Z (n*y.P) B := by
  obtain ⟨δ,K,hd,hk,st⟩ := embedded_carrier y w hb hc
  let a := 1 + B*y.P + b
  have pa : 0<a := by unfold a; exact add_pos (add_pos one_pos (mul_pos hB y.pos)) hb
  let ε := min δ ((b*H-B*arc y.Y y.P)/a)
  have he : 0<ε := lt_min hd (div_pos (sub_pos.mpr margin) pa)
  have hm : ε*a ≤ b*H-B*arc y.Y y.P := (le_div_iff₀ pa).mp (min_le_right _ _)
  refine ⟨ε,max K (C/ε),he,lt_max_of_lt_left hk,?_⟩
  intro n hn X DX Z dX cX pos tang fin
  obtain ⟨hnk,hnc⟩ := max_lt_iff.mp hn
  have hn0 := lt_trans hk hnk
  obtain ⟨simple,reg⟩ := st n hnk X DX dX pos
    (fun x => (tang x).trans (min_le_left _ _))
  refine ⟨simple,reg,arc_pos (mul_pos hn0 y.pos) dX cX reg,?_⟩
  intro x z
  have hi := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (pos x)
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero] at hi
  have h1 := (div_lt_iff₀ he).mp hnc
  have len := mul_le_mul_of_nonneg_left (length_transfer y w hn0 dX cX tang) hB.le
  have d := mul_le_mul_of_nonneg_left hm hn0.le
  unfold a at d
  linarith only [d,len,hi,fin (x/n) z,h1]

end

end MigrationGeometry.Density
