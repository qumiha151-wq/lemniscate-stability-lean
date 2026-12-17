import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Ring.Periodic

/-! Lower chord bounds for periodic curves and open carriers. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-- The oriented shorter-arc test for a parametrized simple loop. -/
def ShortSimple (f : ℝ → ℂ) (P : ℝ) : Prop :=
  ∀ x h : ℝ, 0 < h → h ≤ P/2 → f (x+h) ≠ f x

/-- A uniform lower chord estimate on a range of parameter increments. -/
def Chord (f : ℝ → ℂ) (c D : ℝ) : Prop :=
  ∀ x h : ℝ, 0 < h → h ≤ D → c*h ≤ ‖f (x+h)-f x‖

theorem chord_simple {f : ℝ → ℂ} {c P : ℝ} (hc : 0 < c)
    (h : Chord f c (P/2)) : ShortSimple f P := by
  intro x d hd him eq
  have a := h x d hd him
  rw [eq, sub_self,norm_zero] at a
  exact (mul_pos hc hd).not_ge a

namespace Circle

variable {f : ℝ → ℂ} {P : ℝ}

theorem reduce (hp : 0<P) (x : ℝ) :
    ∃ j : ℤ, x-j • P ∈ Icc 0 P := by
  refine ⟨⌊x/P⌋, ?_⟩
  rw [zsmul_eq_mul]
  exact ⟨Int.sub_floor_div_mul_nonneg x hp,(Int.sub_floor_div_mul_lt x hp).le⟩

theorem uniform (hp : 0<P) (per : Function.Periodic f P) (con : Continuous f) :
    UniformContinuous f := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hd,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (con.continuousOn : ContinuousOn f (Icc (-1) (P+1)))) ε hε
  refine ⟨min 1 δ,lt_min one_pos hd,?_⟩
  intro x y h
  obtain ⟨k,hk⟩ := reduce hp x
  rw [Real.dist_eq,lt_min_iff,abs_lt] at h
  have a : x - k • P ∈ Icc (-1) (P+1) := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  have b : y - k • P ∈ Icc (-1) (P+1) := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  have r := u _ a _ b (by rw [Real.dist_eq,sub_sub_sub_cancel_right]; exact h.2)
  simpa only [per.sub_zsmul_eq] using r

theorem min_speed (hp : 0<P) (per : Function.Periodic f P) (con : Continuous f)
    (nz : ∀ x, f x ≠ 0) : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ ‖f x‖ := by
  obtain ⟨z,⟨x,rfl⟩,hx⟩ := (per.compact_of_continuous hp.ne' con).exists_isMinOn
    (range_nonempty f) continuous_norm.continuousOn
  exact ⟨‖f x‖,norm_pos_iff.mpr (nz x),fun a => hx (mem_range_self a)⟩

end Circle

end

section

/-- Freeze a complex multiplier on a chord and integrate the speed error. -/
theorem chord_freeze {X F DX DF : ℝ → ℂ} {x h L : ℝ} {z : ℂ}
    (hh : 0 < h)
    (dX : ∀ a, HasDerivAt X (DX a) a)
    (dF : ∀ a, HasDerivAt F (DF a) a)
    (err : ∀ a ∈ Icc x (x+h), ‖DX a - z * DF a‖ ≤ L) :
    ‖z‖ * ‖F (x+h)-F x‖ ≤ ‖X (x+h)-X x‖ + L * h := by
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun a => X a-z*F a) (f' := fun a => DX a-z*DF a)
    (fun a _ => ((dX a).sub ((dF a).const_mul z)).hasDerivWithinAt)
    err (convex_Icc x (x+h)) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  rw [show X (x+h)-z*F (x+h)-(X x-z*F x) = (X (x+h)-X x) - z*(F (x+h)-F x) by ring,
    add_sub_cancel_left,Real.norm_eq_abs,abs_of_pos hh,norm_sub_rev] at k
  have b := (norm_sub_norm_le (z*(F (x+h)-F x)) (X (x+h)-X x)).trans k
  rw [norm_mul] at b
  linarith

/-- Every compact family of close parameter pairs on one regular periodic
    tangent field has uniform linear separation. -/
theorem chord_local {F T : ℝ → ℂ} {P : ℝ} (hp : 0<P)
    (d : ∀ x, HasDerivAt F (T x) x) (con : Continuous T)
    (per : Function.Periodic T P) (reg : ∀ x, T x ≠ 0) :
    ∃ m r : ℝ, 0<m ∧ 0<r ∧ Chord F m r := by
  obtain ⟨b,hb,low⟩ := Circle.min_speed hp per con reg
  obtain ⟨r,hr,u⟩ := Metric.uniformContinuous_iff.mp
    (Circle.uniform hp per con) (b/2) (by positivity)
  refine ⟨b/2,r/2,by positivity,by positivity,?_⟩
  intro x h hh sm
  have t (a : ℝ) (ha : a ∈ Icc x (x+h)) : ‖T a - T x * (1:ℂ)‖ ≤ b/2 := by
    rw [mul_one,← dist_eq_norm]
    exact (u (a := a) (b := x) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [ha.1,ha.2])).le
  have w := chord_freeze (F := fun y => (y : ℂ)) hh d
    (fun q => by simpa only [Complex.ofReal_one] using (hasDerivAt_id' q).ofReal_comp) t
  rw [← Complex.ofReal_sub,add_sub_cancel_left,Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh] at w
  linarith [mul_le_mul_of_nonneg_right (low x) hh.le]

end

section

/-- An immersed periodic or translation-periodic arc has a quantitative
separation estimate on each fixed range free of exact coincidences. -/
theorem chord_range {F T : ℝ → ℂ} {P D : ℝ} (hp : 0<P) (hD : 0<D)
    (d : ∀ x, HasDerivAt F (T x) x) (con : Continuous T)
    (per : Function.Periodic T P) (reg : ∀ x, T x ≠ 0)
    (trans : ∀ h, Function.Periodic (fun x => F (x+h)-F x) P)
    (sep : ∀ x h, 0<h → h≤D → F (x+h)≠F x) :
    ∃ m : ℝ, 0<m ∧ Chord F m D := by
  obtain ⟨b,r,hb,hr,small⟩ := chord_local hp d con per reg
  let S := Icc 0 P ×ˢ Icc (min r D) D
  have cp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have ne : S.Nonempty := ⟨(0,D),left_mem_Icc.mpr hp.le,right_mem_Icc.mpr (min_le_right _ _)⟩
  have ct : Continuous F := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  let g (w : ℝ × ℝ) := ‖F (w.1+w.2)-F w.1‖
  obtain ⟨z,hz,mn⟩ := cp.exists_isMinOn ne (show ContinuousOn g S by
    unfold g
    exact ((ct.comp (continuous_fst.add continuous_snd)).sub (ct.comp continuous_fst)).norm.continuousOn)
  have pos : 0<g z := norm_pos_iff.mpr (sub_ne_zero.mpr
    (sep z.1 z.2 (lt_of_lt_of_le (lt_min hr hD) hz.2.1) hz.2.2))
  refine ⟨min b (g z / D),lt_min hb (div_pos pos hD),?_⟩
  intro x h hh hd
  by_cases h1 : h ≤ r
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le) (small x h hh h1)
  obtain ⟨k,hk⟩ := Circle.reduce hp x
  have lo := mn (show (x-k • P,h) ∈ S from
    ⟨hk,le_trans (min_le_left _ _) (le_of_not_ge h1),hd⟩)
  change g z ≤ ‖F (x-k • P+h)-F (x-k • P)‖ at lo
  have back : F (x-k • P+h)-F (x-k • P) = F (x+h)-F x := (trans h).sub_zsmul_eq k
  rw [back] at lo
  exact calc
    _ ≤ g z / D * h := mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le
    _ ≤ g z / D * D := mul_le_mul_of_nonneg_left hd (div_pos pos hD).le
    _ = g z := div_mul_cancel₀ _ hD.ne'
    _ ≤ _ := lo

theorem chord_loop {F T : ℝ → ℂ} {P : ℝ} (hp : 0<P)
    (d : ∀ x, HasDerivAt F (T x) x) (con : Continuous T)
    (per : Function.Periodic T P) (reg : ∀ x, T x ≠ 0)
    (loop : Function.Periodic F P) (sep : ShortSimple F P) :
    ∃ m : ℝ, 0<m ∧ Chord F m (P/2) := by
  apply chord_range hp (by positivity) d con per reg _ sep
  intro h x
  change F (x+P+h) - F (x+P) = F (x+h)-F x
  rw [add_right_comm x P h,loop,loop]

theorem chord_line {F T : ℝ → ℂ} {P D : ℝ} {a : ℂ} (hp : 0<P) (hD : 0 < D)
    (d : ∀ x, HasDerivAt F (T x) x) (con : Continuous T)
    (per : Function.Periodic T P) (reg : ∀ x, T x ≠ 0)
    (line : ∀ x, F (x+P)=F x+a) (inc : StrictMono fun x => (F x).re) :
    ∃ m : ℝ, 0<m ∧ Chord F m D := by
  apply chord_range hp hD d con per reg
  · intro h x
    change F (x+P+h) - F (x+P) = F (x+h)-F x
    rw [add_right_comm x P h,line,line,add_sub_add_right_eq_sub]
  intro x h hh _ eq
  have w : (F x).re < (F (x+h)).re := inc (by linarith)
  rw [eq] at w
  exact lt_irrefl _ w

end

end MigrationGeometry.Density
