import LengthGrowth.Scale.Decay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! The unit kernel and the two ways of measuring energy on intervals. -/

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

/-- Only the restriction to [-1,1] is used. Its first three derivatives
vanish at the two endpoints. -/
def ρ (u : ℝ) : ℝ := 315/256 * (1-u^2)^4
def ρ₁ (u : ℝ) : ℝ := -(315/32)*u*(1-u^2)^3
def ρ₂ (u : ℝ) : ℝ := 315/32 * (7*u^2-1)*(1-u^2)^2
def ρ₃ (u : ℝ) : ℝ := 315/16 * u*(9-21*u^2)*(1-u^2)

theorem dρ (x : ℝ) : HasDerivAt ρ (ρ₁ x) x := by
  apply ((((hasDerivAt_id' x).pow 2).const_sub 1).pow 4 |>.const_mul (315/256)).congr_deriv
  simp only [Pi.pow_apply]
  unfold ρ₁
  ring

theorem dρ₁ (x : ℝ) : HasDerivAt ρ₁ (ρ₂ x) x := by
  apply (((hasDerivAt_id' x).const_mul (-(315/32))).mul
    ((((hasDerivAt_id' x).pow 2).const_sub 1).pow 3)).congr_deriv
  simp only [Pi.pow_apply]
  unfold ρ₂
  ring

theorem dρ₂ (x : ℝ) : HasDerivAt ρ₂ (ρ₃ x) x := by
  apply ((((((hasDerivAt_id' x).pow 2).const_mul 7).sub_const 1).const_mul (315/32)).mul
    ((((hasDerivAt_id' x).pow 2).const_sub 1).pow 2)).congr_deriv
  simp only [Pi.pow_apply]
  unfold ρ₃
  ring

@[fun_prop] theorem cρ : Continuous ρ := continuous_iff_continuousAt.mpr fun x => (dρ x).continuousAt
@[fun_prop] theorem cρ₁ : Continuous ρ₁ := continuous_iff_continuousAt.mpr fun x => (dρ₁ x).continuousAt
@[fun_prop] theorem cρ₂ : Continuous ρ₂ := continuous_iff_continuousAt.mpr fun x => (dρ₂ x).continuousAt
@[fun_prop] theorem cρ₃ : Continuous ρ₃ := by unfold ρ₃; fun_prop

theorem mass : (∫ u in (-1:ℝ)..1, ρ u) = 1 := by
  let f := fun x : ℝ => 315/256 * (x-4*x^3/3+6*x^5/5-4*x^7/7+x^9/9)
  have d (x : ℝ) : HasDerivAt f (ρ x) x := by
    have a := hasDerivAt_id' x
    have h := ((((a.sub (((a.pow 3).const_mul 4).div_const 3)).add
      (((a.pow 5).const_mul 6).div_const 5)).sub
        (((a.pow 7).const_mul 4).div_const 7)).add ((a.pow 9).div_const 9)).const_mul (315/256)
    apply h.congr_deriv
    unfold ρ
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (cρ.intervalIntegrable ..)]
  norm_num [f]

theorem ρpos (x : ℝ) : 0 ≤ ρ x := by unfold ρ; positivity

theorem ρcap {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : ρ x ≤ 2 := by
  have q : x^2 ≤ 1 := by nlinarith only [hx.1,hx.2]
  have w := pow_le_one₀ (sub_nonneg.mpr q) (sub_le_self 1 (sq_nonneg x)) (n:=4)
  unfold ρ
  linarith

theorem ρlb {x u : ℝ} (v : 0 ≤ u) (h : |x| ≤ 1-u) : u^4 ≤ ρ x := by
  have a : u ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  exact (pow_le_pow_left₀ v a 4).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem weight_derivs {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    ρ₁ x^2 ≤ 100 * ρ x ∧ ρ₂ x^2 ≤ 4000 * ρ x ∧ |ρ₃ x| ≤ 300 := by
  have w : |x| ≤ 1 := abs_le.mpr hx
  have q : x^2 ≤ 1 := by nlinarith only [hx.1,hx.2]
  have i : 0 ≤ 1-x^2 := sub_nonneg.mpr q
  have j : 1-x^2 ≤ 1 := sub_le_self _ (by positivity)
  have r : x^2 * (1-x^2)^2 ≤ 1 := mul_le_one₀ q (sq_nonneg _) (pow_le_one₀ i j)
  have y : (7*x^2-1)^2 ≤ 36 := by nlinarith [sq_nonneg x]
  have z : |9-21*x^2| ≤ 12 := by rw [abs_le]; constructor <;> nlinarith
  unfold ρ ρ₁ ρ₂ ρ₃
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right r (pow_nonneg i 4), pow_nonneg i 4]
  · linarith only [mul_le_mul_of_nonneg_right y (pow_nonneg i 4),pow_nonneg i 4]
  · simp only [abs_mul, abs_of_nonneg i, abs_of_pos (by norm_num : (0:ℝ) < 315/16)]
    calc
      _ ≤ (315:ℝ)/16*1*12*1 := by gcongr
      _ ≤ _ := by norm_num

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

def cut (a x : ℝ) := min 1 (max 0 (2*a-x)/a)

theorem cut01 {a : ℝ} (ha : 0 < a) (x : ℝ) : cut a x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_left ..) ha.le),min_le_left ..⟩

theorem cut_lo {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) : cut a x = 1 := by
  apply min_eq_left
  exact (one_le_div ha).mpr (le_trans (by linarith : a ≤ 2*a-x) (le_max_right ..))

theorem cut_hi {a x : ℝ} (hx : 2*a ≤ x) : cut a x = 0 := by
  unfold cut
  rw [max_eq_left (sub_nonpos.mpr hx),zero_div,min_eq_right zero_le_one]

theorem cut_mono {a x y : ℝ} (ha : 0 < a) (h : x ≤ y) : cut a y ≤ cut a x := by
  unfold cut
  gcongr

@[fun_prop] theorem c_cut (a : ℝ) : Continuous (cut a) := by unfold cut; fun_prop

def box (e : ℝ → ℝ) (r x : ℝ) := r * ∫ y in x-r..x+r, e y

def part (e f : ℝ → ℝ) (a r x : ℝ) := cut a (box e r x) * f x

def portion (L a : ℝ) (e f : ℝ → ℝ) (r : ℝ) := ∫ x in (0:ℝ)..L, part e f a r x

def vol (e : ℝ → ℝ) (r x : ℝ) := ∫ u in (-1:ℝ)..1, e (x-r*u)

def ave (e : ℝ → ℝ) (r x : ℝ) := ∫ u in (-1:ℝ)..1, ρ u * e (x-r*u)

def load (e : ℝ → ℝ) (r x : ℝ) := r^2 * ave e r x

theorem swap_box {e : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    vol e r x = r⁻¹ * ∫ s in x-r..x+r, e s := by
  unfold vol
  rw [intervalIntegral.integral_comp_mul_left (fun w => e (x-w)) hr]
  simp only [mul_neg,mul_one,smul_eq_mul]
  rw [intervalIntegral.integral_comp_sub_left,sub_neg_eq_add]

theorem box_eq (e : ℝ → ℝ) (r x : ℝ) : box e r x = r^2 * vol e r x := by
  by_cases h : r = 0
  · simp [h,box]
  rw [swap_box h]
  unfold box
  field_simp

theorem c_box {e : ℝ → ℝ} (he : Continuous e) : Joint (box e) := by
  simp only [Joint,box_eq,vol]
  apply (continuous_fst.pow 2).mul
  exact c_int (f:=fun (z : ℝ × ℝ) u => e (z.2-z.1*u))
    (he.comp ((continuous_snd.comp continuous_fst).sub
      ((continuous_fst.comp continuous_fst).mul continuous_snd))) _ _

theorem c_part {e f : ℝ → ℝ} (he : Continuous e) (hf : Continuous f) (a : ℝ) :
    Joint (part e f a) :=
  ((c_cut a).comp (c_box he)).mul (hf.comp continuous_snd)

theorem c_portion {e f : ℝ → ℝ} (he : Continuous e) (hf : Continuous f) (a L : ℝ) :
    Continuous (portion L a e f) :=
  c_int (f:=part e f a) (c_part he hf a) 0 L

theorem p_box {e : ℝ → ℝ} {L : ℝ} (pe : Function.Periodic e L) (r : ℝ) :
    Function.Periodic (box e r) L := by
  intro x
  rw [box_eq,box_eq]
  apply congrArg (fun t : ℝ => r^2*t)
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [add_sub_right_comm,pe]

theorem p_part {e f : ℝ → ℝ} {L : ℝ} (pe : Function.Periodic e L)
    (pf : Function.Periodic f L) (a r : ℝ) : Function.Periodic (part e f a r) L := by
  intro x
  unfold part
  rw [p_box pe,pf]

theorem box_mono {e : ℝ → ℝ} (he : Continuous e) (ne : ∀ x, 0 ≤ e x)
    {r R x y : ℝ} (hr : 0 ≤ r) (lt : y-R ≤ x-r) (rt : x+r ≤ y+R) :
    box e r x ≤ box e R y :=
  mul_le_mul (by linarith) (intervalIntegral.integral_mono_interval lt (by linarith) rt
    (Eventually.of_forall ne) (he.intervalIntegrable ..))
      (intervalIntegral.integral_nonneg_of_forall (by linarith) ne) (by linarith)

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

theorem ave_eq (e : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    load e r x = r * ∫ y in x-r..x+r, ρ ((x-y)/r) * e y := by
  have w := box_eq (fun y => ρ ((x-y)/r) * e y) r x
  simp only [box,vol] at w
  rw [w]
  unfold load ave
  apply congrArg (fun t : ℝ => r^2*t)
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [show (x-(x-r*u))/r=u by field_simp;ring]

theorem load_nonneg {e : ℝ → ℝ} (ne : ∀ x, 0 ≤ e x) (r x : ℝ) : 0 ≤ load e r x :=
  mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg_of_forall (by norm_num)
    (fun _ => mul_nonneg (ρpos _) (ne _)))

theorem load_box {e : ℝ → ℝ} (ce : Continuous e) (ne : ∀ x, 0 ≤ e x) (r x : ℝ) :
    load e r x ≤ 2*box e r x := by
  rw [box_eq,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  unfold vol ave
  rw [← intervalIntegral.integral_const_mul]
  have w : Continuous (fun u => e (x-r*u)) :=
    ce.comp (continuous_const.sub (continuous_const.mul continuous_id))
  exact intervalIntegral.integral_mono_on (by norm_num) ((cρ.mul w).intervalIntegrable ..)
    ((w.const_mul _).intervalIntegrable ..)
    (fun _ hu => mul_le_mul_of_nonneg_right (ρcap hu) (ne _))

theorem core_bound {e : ℝ → ℝ} (ce : Continuous e) (ne : ∀ x, 0 ≤ e x)
    {r l y x t : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (inside : |x-y| + l ≤ r*(1-t)) :
    r*t^4*(∫ z in y-l..y+l, e z) ≤ load e r x := by
  rw [ave_eq e hr,mul_assoc,← intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have mid := abs_le.mp (le_sub_iff_add_le.mpr inside)
  have c : Continuous (fun z => ρ ((x-z)/r)*e z) :=
    (cρ.comp ((continuous_const.sub continuous_id).div_const _)).mul ce
  apply le_trans _ (intervalIntegral.integral_mono_interval
    (a:=y-l) (b:=y+l) (by nlinarith only [mid.2,hr,ht]) (by linarith)
    (by nlinarith only [mid.1,hr,ht])
    (Eventually.of_forall (fun z => mul_nonneg (ρpos _) (ne z))) (c.intervalIntegrable ..))
  apply intervalIntegral.integral_mono_on (by linarith) ((ce.const_mul _).intervalIntegrable ..)
    (c.intervalIntegrable ..)
  intro z hz
  apply mul_le_mul_of_nonneg_right _ (ne z)
  apply ρlb ht
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_le]
  constructor <;> linarith only [hz.1,hz.2,mid.1,mid.2]

def edge (b r u : ℝ) := finer b (2*r) (1-|u|)

structure Choice (a b δ ε : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  b1 : b ≤ 1/4
  large : 4*a ≤ ε
  small : 32*b*δ ≤ a
  size : ε ≤ δ

theorem choose_scales {δ ε : ℝ} (he : 0 < ε) (h : ε ≤ δ) :
    ∃ a b : ℝ, Choice a b δ ε := by
  have hd := he.trans_le h
  refine ⟨ε/4, ε/(128*δ), ?_⟩
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, h⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · linarith
  · exact le_of_eq (by field_simp; norm_num)

theorem edge_bounds {r b u : ℝ} (hr : 0 < r) (hb : 0 < b) (h1 : b ≤ 1/4)
    (hu : u ∈ Icc (-1:ℝ) 1) :
    0 ≤ edge b r u ∧ edge b r u ≤ b * (2*r) ∧
    |r*u| + edge b r u ≤ r*(1-(1-|u|)/2) := by
  have v : 0 ≤ 1-|u| := sub_nonneg.mpr (abs_le.mpr hu)
  have w := sub_le_self (1:ℝ) (abs_nonneg u)
  have p : (1-|u|)^4 ≤ 1-|u| := pow_le_of_le_one v w (by norm_num)
  have q := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ b * (2*r))
  unfold edge finer
  rw [abs_mul,abs_of_pos hr]
  have j := mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ b * (2*r))
  have l := mul_le_mul_of_nonneg_right h1 (mul_nonneg hr.le v)
  exact ⟨by positivity,by linarith,by linarith⟩

end

end LengthGrowth.Scale
