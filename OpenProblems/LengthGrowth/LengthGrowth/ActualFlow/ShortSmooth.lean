import LengthGrowth.ActualFlow.ShortCurve
import LengthGrowth.ActualFlow.ShortPowers
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Global regularity and the Frenet coordinates of the recovered position. -/

noncomputable section
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Profile
open Matching.Front

variable (a : Profile)

private theorem lift_order {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {n : ℕ} (hd : ∀ s, HasDerivAt f (g s) s) (hg : ContDiff ℝ n g) :
    ContDiff ℝ (n+1 : ℕ) f := by
  rw [Nat.cast_succ]
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun s => (hd s).differentiableAt, by simp, ?_⟩
  rwa [show deriv f = g from funext fun s => (hd s).deriv]

/-- The polynomial profile equations bootstrap all four coordinates together. -/
theorem smooth :
    ContDiff ℝ ∞ a.k ∧ ContDiff ℝ ∞ a.p ∧ ContDiff ℝ ∞ a.F ∧ ContDiff ℝ ∞ a.G := by
  have each (n : ℕ) :
      ContDiff ℝ n a.k ∧ ContDiff ℝ n a.p ∧ ContDiff ℝ n a.F ∧ ContDiff ℝ n a.G := by
    induction n with
    | zero =>
      have base {f g : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (g s) s) : ContDiff ℝ 0 f :=
        contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt)
      exact ⟨base a.dk, base a.dp, base a.dF, base a.dG⟩
    | succ n ih =>
      obtain ⟨k, p, f, g⟩ := ih
      exact ⟨lift_order a.dk p, lift_order a.dp (f.sub ((k.pow 3).div_const 2)),
        lift_order a.dF ((k.mul g).add contDiff_const),
        lift_order a.dG (contDiff_const.sub (k.mul f))⟩
  exact ⟨contDiff_infty.mpr fun n => (each n).1,
    contDiff_infty.mpr fun n => (each n).2.1,
    contDiff_infty.mpr fun n => (each n).2.2.1,
    contDiff_infty.mpr fun n => (each n).2.2.2⟩

theorem direction_smooth : ContDiff ℝ ∞ a.direction := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s =>
      (a.direction_deriv s).continuousAt)
  | succ n ih =>
    have hk : ContDiff ℝ n (fun s => (a.k s : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_infty.mp a.smooth.1 n)
    exact lift_order a.direction_deriv ((hk.mul contDiff_const).mul ih)

theorem place_smooth : ContDiff ℝ ∞ a.place := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s => (a.place_deriv s).differentiableAt, ?_⟩
  rw [show deriv a.place = a.direction from funext fun s => (a.place_deriv s).deriv]
  exact a.direction_smooth

/-- The scalar projections used in the moment balance are the actual
coordinates in the orthonormal frame with first vector direction. -/
theorem place_projections (s : ℝ) :
    a.place s = (↑(qX a s) + ↑(hX a s) * Complex.I) * a.direction s := by
  have hc : 0 < 1 / 4 + a.w ^ 2 := by positivity
  have he : ((1:ℂ)/2 - ↑a.w * Complex.I) * (↑(qX a s) + ↑(hX a s) * Complex.I) =
      ↑(a.G s) - ↑(a.F s) * Complex.I := by
    apply Complex.ext <;> simp <;> unfold qX hX <;> field_simp <;> ring
  apply mul_left_cancel₀ a.D_ne
  rw [a.place_eq, ← mul_assoc, he]

open scoped ComplexConjugate

theorem place_coordinates (s : ℝ) :
    (a.place s * conj (a.direction s)).re = qX a s ∧
    (a.place s * conj (a.direction s)).im = hX a s := by
  rw [a.place_projections, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    a.direction_norm]
  simp

/-- The moment law for the curve and its actual unit tangent. -/
theorem half_tangential (h : Matching.Front a) :
    Filter.Tendsto (fun s => ∫ x in (0:ℝ)..s,
      (a.place x * conj (a.direction x)).re * a.F x)
      Filter.atTop (nhds (-1/2)) := by
  simp_rw [fun s => (a.place_coordinates s).1]
  exact h.half_qF

#print axioms place_coordinates
#print axioms half_tangential

#print axioms smooth
#print axioms direction_smooth
#print axioms place_smooth
#print axioms place_projections

end LengthGrowth.RotatingFront.Profile
