import LengthGrowth.Scale.Universal

/-! Time derivative of length measured on the small energy region. -/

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

def stretch (N : ℝ) := 10^18*N^2
theorem stretch_nn (N : ℝ) : 0 ≤ stretch N := by unfold stretch; positivity

theorem cheap_length {N u z x : ℝ} (f : CutBound N)
    (m : z^2 = 1+u) (w : 1 ≤ z) (a : 0 ≤ x) :
    N/2*(2300000*z^2*u)+128*z*x ≤ stretch N*(u^2+x^2)+1/32 := by
  have c := f.one
  have i : 1 ≤ N^2 := by nlinarith only [c]
  have j : N ≤ N^2 := by nlinarith only [c]
  have k := mul_le_mul_of_nonneg_right j (sq_nonneg u)
  have l := mul_le_mul_of_nonneg_right i (sq_nonneg x)
  have b := mul_le_mul_of_nonneg_right i (sq_nonneg u)
  have d : z ≤ 1+u := by nlinarith only [m,w]
  have p := mul_le_mul_of_nonneg_right d a
  unfold stretch
  rw [m]
  linarith only [p,k,l,b,sq_nonneg (8*1150000*N*u-1/8),sq_nonneg (1024*x-1/8),
    sq_nonneg (u-x),sq_nonneg x,sq_nonneg u]

def portionLength (p : Arc V) (x : ℝ) := χ (p.read x).A
def Motion.len_t (m : Motion V) (t x : ℝ) :=
  slopeχ ((m.p t).read x).A/2 * (m.rate t x).A
def Motion.change (m : Motion V) (t x : ℝ) :=
  slopeχ ((m.p t).read x).A/2 * (m.mat t x).A +
    (m.p t).speed x * χ ((m.p t).read x).A

namespace Flow
variable [CompleteSpace V] {m : Motion V} {S t : ℝ} (h : Flow m S)
    (ht : t ∈ Ioo 0 S)
include h ht

theorem change_low {N : ℝ} (f : CutBound N) (x : ℝ) (a : load (m.p t).e 1 x ≤ quiet) :
    m.change t x ≤ stretch N*1^2*(vol (m.p t).d 1 x+(m.p t).d x) + 1/(32*1^4) := by
  rw [← Arc.read_A] at a
  let p := m.p t
  have i : |slopeχ (p.read x).A/2| ≤ N/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (f.s _) (by norm_num)
  have y := χ01 (p.read x).A
  have j : |χ (p.read x).A| ≤ 1 := by rw [abs_of_nonneg y.1]; exact y.2
  have k := dot_bound ((h.active ht).K_center a) (le_refl ‖p.F x‖)
  apply (le_abs_self _).trans
  apply (abs_add_bd (abs_mul_bd i (h.At_cost ht a)) (abs_mul_bd k j)).trans
  have c := cheap_length f (p.amp_sq x) (p.amp_one x) (norm_nonneg (p.F x))
  rw [p.noise_sq] at c
  simp only [one_pow,mul_one,Arc.d]
  exact c

omit h ht [CompleteSpace V] in
theorem change_high (x : ℝ) (a : quiet ≤ load (m.p t).e 1 x) :
    m.change t x ≤ 0 := by
  rw [← Arc.read_A] at a
  have j : 2*width < ((m.p t).read x).A := lt_of_lt_of_le
    (by norm_num [width,quiet] : 2*width < quiet) a
  simp [Motion.change,χ_hi j,sχ_hi j]
end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem jointLength : Joint (fun t => portionLength (m.p t)) := cχ.comp h.sound.a
theorem jointLen_t : Joint m.len_t :=
  ((csχ.comp h.sound.a).div_const _).mul h.sound_t.a

theorem timeLen (t : ℝ) (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (fun s => portionLength (m.p s) x) (m.len_t t x) t :=
  (dχ _).comp t (h.step_t t ht x).a

variable [CompleteSpace V] {t : ℝ} (ht : t ∈ Ioo 0 S)
include ht
theorem len_flux_s (x : ℝ) :
    HasDerivAt (fun y => (m.p t).v y*portionLength (m.p t) y)
      (m.len_t t x - m.change t x) x := by
  have q := (dχ _).comp x ((h.active ht).step x).a
  apply ((h.v_s ht x).mul q).congr_deriv
  simp only [Function.comp_apply,Motion.len_t,Motion.change,Motion.mat,Data.transport]
  ring

omit [CompleteSpace V] ht in
theorem c_change (t : ℝ) : Continuous (m.change t) := by
  have k : Continuous (fun x => (m.mat t x).A) :=
    (right (f:=fun t x => (m.rate t x).A) h.sound_t.a t).sub
      ((right h.cv t).mul (right (f:=fun t x => ((m.p t).slope x).A) h.sound_s.a t))
  exact ((csχ.comp (right (f:=fun t x => ((m.p t).read x).A) h.sound.a t)).div_const _).mul
    k |>.add ((right h.cSpeed t).mul (right h.jointLength t))

theorem len_rate : HasDerivAt (m.total portionLength)
    (∫ x in (0:ℝ)..m.L t, m.change t x) t := by
  apply h.integrated ht h.jointLength h.jointLen_t h.timeLen (h.c_change t) (h.len_flux_s ht)
  have a := h.jump ht 0
  have b := (h.active ht).periodic 0
  rw [zero_add] at a b
  rw [a,portionLength,b,portionLength]
  ring

theorem change_total (y : Tuning) :
    (∫ x in (0:ℝ)..m.L t, m.change t x) ≤
    stretch y.N * (2*1)^2 * layer y.b (2*1) (m.Dcut y.a t) +
      m.L t/(2*(2*1)^4) := by
  have g := h.active ht
  exact y.q.time_length g.ce (m.p t).en one_pos g.pos.le g.pe (stretch_nn y.N)
    g.cd (m.p t).dn g.pd (h.c_change t) (h.change_low ht y.cut) (change_high (m:=m) (t:=t))

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def visible (e : ℝ → ℝ) (L r : ℝ) := ∫ x in (0:ℝ)..L, χ (load e r x)

def Motion.layerL (m : Motion V) (t R : ℝ) := visible (m.p t).e (m.L t) (R/2)

theorem visible_zero (e : ℝ → ℝ) (L : ℝ) : visible e L 0 = L := by
  simp only [visible,load,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,
    χ_lo width_pos,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]

theorem visible_cap (e : ℝ → ℝ) {L : ℝ} (hl : 0 < L) (r : ℝ) :
    visible e L r ≤ L := by
  have j : (∫ x in (0:ℝ)..L, χ (load e r x)) ≤ ∫ _ in (0:ℝ)..L, (1:ℝ) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hl.le _ (continuous_const.intervalIntegrable ..)
    exact Eventually.of_forall fun x _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (χ01 _).1]
      exact (χ01 _).2
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at j

namespace Motion
variable (m : Motion V)
theorem view_eq {r : ℝ} (hr : 0 < r) :
    (fun s => m.layerL s (2*r)) = fun s => r * (m.zoom r).total portionLength (s/r^4) := by
  funext t
  rw [layerL,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),total,m.clock _ _ hr,m.clockL _ _ hr]
  have v : (∫ x in (0:ℝ)..m.L t/r, portionLength ((m.p t).zoom r) x) =
      1/r*visible (m.p t).e (m.L t) r := by
    apply scale_int hr
    intro x
    rw [portionLength,Arc.read_A,Arc.zoom_load,one_mul]
  rw [v,← mul_assoc,mul_one_div,div_self hr.ne',one_mul]

end Motion

namespace Flow
variable {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem view_cont {r : ℝ} (hr : 0 < r) : Continuous (fun s => m.layerL s (2*r)) := by
  rw [m.view_eq hr]
  have g := h.zoom hr
  exact ((c_total (I:=portionLength) g.cl g.jointLength).comp
    (continuous_id.div_const _)).const_mul _

theorem view_rate [CompleteSpace V] (y : Tuning) {t r : ℝ}
    (ht : t ∈ Ioo 0 S) (hr : 0 < r) :
    ∃ z : ℝ, HasDerivAt (fun s => m.layerL s (2*r)) z t ∧
      z ≤ stretch y.N * (2*r)^2 * layer y.b (2*r) (m.Dcut y.a t) + m.L t/(2*(2*r)^4) := by
  have g := h.zoom hr
  have c := clock_back hr ht
  have u := g.change_total c y
  have v := ((g.len_rate c).comp t ((hasDerivAt_id' t).div_const (r^4))).const_mul r
  rw [m.view_eq hr]
  refine ⟨_,v,?_⟩
  have e : (m.zoom r).Dcut y.a (t/r^4) =
      portion (m.L t/r) y.a ((m.p t).zoom r).e ((m.p t).zoom r).d := by
    funext R
    rw [Motion.Dcut,portions,Motion.e,Motion.d,m.clockL _ _ hr,m.clock _ _ hr]
  rw [e,m.clockL _ _ hr,layer_scaled ((m.p t).zoom_pd hr (m.L t) y.a),mul_one,
    mul_comm r (2:ℝ)] at u
  rw [m.clockL _ _ hr]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (by positivity :
    0 ≤ 1/r^4)) hr.le).trans
  apply le_of_eq
  unfold Motion.Dcut portions Motion.e Motion.d
  field_simp

end Flow

end

end LengthGrowth.Scale
