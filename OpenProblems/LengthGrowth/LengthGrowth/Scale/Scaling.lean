import LengthGrowth.Scale.Motion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Scaling the solution, the weights and the localized integrals. -/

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

def Arc.zoom (p : Arc V) (r : ℝ) : Arc V where
  X := fun y => r⁻¹ • p.X (r*y)
  T := fun y => p.T (r*y)
  K := fun y => r • p.K (r*y)
  W := fun y => r^2 • p.W (r*y)
  F := fun y => r^3 • p.F (r*y)
  F₁ := fun y => r^4 • p.F₁ (r*y)
  F₂ := fun y => r^5 • p.F₂ (r*y)
  v := fun y => r^3 * p.v (r*y)

namespace Arc
variable (p : Arc V)
theorem zoom_e (r y : ℝ) : (p.zoom r).e y = r^2*p.e (r*y) := by
  simp only [e,zoom,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring
theorem zoom_d (r y : ℝ) : (p.zoom r).d y = r^6*p.d (r*y) := by
  simp only [d,zoom,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring
theorem zoom_Ks (r y : ℝ) : (p.zoom r).Ks y = r^2 • p.Ks (r*y) := by
  rw [Ks, Ks, zoom_e]
  dsimp only [zoom]
  module

theorem zoom_Xv (r y : ℝ) : (p.zoom r).Xv y = r^3 • p.Xv (r*y) := by
  dsimp only [Xv,zoom]
  module

theorem zoom_load (r y : ℝ) : load (p.zoom r).e 1 y = load p.e r (r*y) := by
  unfold load ave
  rw [one_pow,one_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [zoom_e,mul_sub,one_mul]
  ring

end Arc

theorem chain_r {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a : G} {x r : ℝ} (d : HasDerivAt f a (r*x)) :
    HasDerivAt (fun y => f (r*y)) (r • a) x :=
  d.scomp x (hasDerivAt_const_mul _)

theorem Curve.zoom {p : Arc V} {L r : ℝ} (h : Curve p L) (hr : 0 < r) :
    Curve (p.zoom r) (L/r) := by
  constructor
  · exact div_pos h.pos hr
  · exact fun _ => h.unit _
  · intro y
    dsimp [Arc.zoom]
    rw [mul_add,mul_div_cancel₀ _ hr.ne',h.close]
  · intro y
    apply ((chain_r (r:=r) (x:=y) (h.Xs _)).const_smul (r⁻¹)).congr_deriv
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    rfl
  · intro y
    exact chain_r (r:=r) (h.Ts _)
  · intro y
    apply ((chain_r (r:=r) (x:=y) (h.Ks _)).const_smul r).congr_deriv
    rw [Arc.zoom_Ks,smul_smul,sq]
  · intro y
    apply ((chain_r (r:=r) (x:=y) (h.Ws _)).const_smul (r^2)).congr_deriv
    rw [smul_smul,← pow_succ]
    rfl
  · intro y
    apply ((chain_r (r:=r) (x:=y) (h.Fs _)).const_smul (r^3)).congr_deriv
    rw [smul_smul,← pow_succ]
    rfl
  · intro y
    apply ((chain_r (r:=r) (x:=y) (h.Fss _)).const_smul (r^4)).congr_deriv
    rw [smul_smul,← pow_succ]
    rfl
  · exact continuous_const.smul (h.cc.comp (continuous_const.mul continuous_id))

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Motion.zoom (m : Motion V) (r : ℝ) : Motion V where
  p := fun t => (m.p (r^4*t)).zoom r
  L := fun t => m.L (r^4*t) / r
  Lt := fun t => r^3 * m.Lt (r^4*t)
  vs := fun t x => r^4 * m.vs (r^4*t) (r*x)
  Tt := fun t x => r^4 • m.Tt (r^4*t) (r*x)
  Kt := fun t x => r^5 • m.Kt (r^4*t) (r*x)

theorem zoom_joint {G : Type*} [TopologicalSpace G] {f : ℝ → ℝ → G} (cf : Joint f)
    (r : ℝ) : Joint (fun t x => f (r^4*t) (r*x)) :=
  cf.comp ((continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul continuous_snd))

theorem clock_le {r t S : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 (S/r^4)) :
    r^4*t ∈ Icc 0 S :=
  ⟨mul_nonneg (by positivity) ht.1,(le_div_iff₀' (by positivity)).mp ht.2⟩

theorem clock_lt {r t S : ℝ} (hr : 0 < r) (ht : t ∈ Ioo 0 (S/r^4)) :
    r^4*t ∈ Ioo 0 S :=
  ⟨mul_pos (by positivity) ht.1,(lt_div_iff₀' (by positivity)).mp ht.2⟩

theorem Flow.zoom {m : Motion V} {r S : ℝ} (h : Flow m S) (hr : 0 < r) :
    Flow (m.zoom r) (S/r^4) := by
  constructor
  · exact div_pos h.dur (by positivity)
  · exact fun _ ht => (h.slice _ (clock_le hr ht)).zoom hr
  · exact (h.cl.comp (continuous_const.mul continuous_id)).div_const _
  · intro t ht
    apply ((chain_r (x:=t) (r:=r^4) (h.l _ (clock_lt hr ht))).div_const r).congr_deriv
    simp only [smul_eq_mul,Motion.zoom]
    field_simp
  · exact continuous_const.smul (zoom_joint h.cX r)
  · exact zoom_joint h.cT r
  · exact continuous_const.smul (zoom_joint h.cK r)
  · exact continuous_const.smul (zoom_joint h.cW r)
  · exact continuous_const.smul (zoom_joint h.cF r)
  · exact continuous_const.smul (zoom_joint h.cF₁ r)
  · exact continuous_const.smul (zoom_joint h.cF₂ r)
  · exact continuous_const.mul (zoom_joint h.cv r)
  · exact continuous_const.smul (zoom_joint h.ctT r)
  · exact continuous_const.smul (zoom_joint h.ctK r)
  · intro t ht x
    apply ((chain_r (x:=x) (r:=r) (h.sv _ (clock_lt hr ht) _)).const_mul (r^3)).congr_deriv
    simp only [smul_eq_mul,Motion.zoom]
    ring
  · intro t ht x
    exact chain_r (f:=fun u => (m.p u).T (r*x)) (r:=r^4) (h.tT _ (clock_lt hr ht) _)
  · intro t ht x
    apply ((chain_r (f:=fun u => (m.p u).K (r*x)) (x:=t) (r:=r^4)
      (h.tK _ (clock_lt hr ht) _)).const_smul r).congr_deriv
    dsimp only [Motion.zoom]
    module
  · intro t ht x
    apply ((chain_r (f:=fun u => (m.p u).X (r*x)) (x:=t) (r:=r^4)
      (h.eq _ (clock_lt hr ht) _)).const_smul (r⁻¹)).congr_deriv
    dsimp only [Motion.zoom]
    rw [Arc.zoom_Xv,smul_smul,show r⁻¹*r^4=r^3 by field_simp]

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem scale_int {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ} {c : ℝ}
    (h : ∀ x, g x = c * f (r*x)) (L : ℝ) :
    (∫ x in (0:ℝ)..L/r, g x) = c / r * ∫ x in (0:ℝ)..L, f x := by
  rw [show g = fun x => c * f (r*x) from funext h,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hr.ne',
    mul_zero,mul_div_cancel₀ _ hr.ne',smul_eq_mul]
  ring

theorem box_scaled {r : ℝ} {e g : ℝ → ℝ}
    (h : ∀ x, g x = r^2 * e (r*x)) (s x : ℝ) :
    box g s x = box e (r*s) (r*x) := by
  rw [box_eq,box_eq]
  unfold vol
  rw [show g = fun x => r^2 * e (r*x) from funext h,intervalIntegral.integral_const_mul]
  simp only [mul_sub,← mul_assoc]
  ring

theorem portion_scaled {r : ℝ} (hr : 0 < r) {e g f k : ℝ → ℝ} {c : ℝ}
    (he : ∀ x, g x = r^2 * e (r*x)) (hf : ∀ x, k x = c * f (r*x)) (L a s : ℝ) :
    portion (L/r) a g k s = c / r * portion L a e f (r*s) := by
  apply scale_int hr
  intro x
  unfold part
  rw [box_scaled he,hf]
  ring

theorem layer_scaled {r c : ℝ} {P Q : ℝ → ℝ}
    (h : ∀ x, Q x = c * P (r*x)) (b R : ℝ) :
    layer b R Q = c * layer b (r*R) P := by
  unfold layer
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [h,show r * finer b R u = finer b (r*R) u by unfold finer; ring]

theorem expense_scaled {r c : ℝ} {P Q : ℝ → ℝ}
    (h : ∀ x, Q x = c * P (r*x)) (b C R : ℝ) :
    expense b C R Q = c * expense b C (r*R) P := by
  rw [expense,expense,layer_scaled h,h]; ring

namespace Arc
variable (p : Arc V) {r : ℝ}

theorem zoom_pe (hr : 0 < r) (L a s : ℝ) :
    portion (L/r) a (p.zoom r).e (p.zoom r).e s = r * portion L a p.e p.e (r*s) := by
  rw [portion_scaled hr (p.zoom_e r) (p.zoom_e r), show r^2/r = r by field_simp]
theorem zoom_pd (hr : 0 < r) (L a s : ℝ) :
    portion (L/r) a (p.zoom r).e (p.zoom r).d s = r^5 * portion L a p.e p.d (r*s) := by
  rw [portion_scaled hr (p.zoom_e r) (p.zoom_d r), show r^6/r = r^5 by field_simp]

end Arc

end

end LengthGrowth.Scale
