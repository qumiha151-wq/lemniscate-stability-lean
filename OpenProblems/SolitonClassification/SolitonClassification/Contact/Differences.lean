import SolitonClassification.Contact.Thirteen

/-! Continuity of the coefficients and differentiation along two solutions. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Explicit

namespace State
variable {x y : ℝ → State} {t μ a b : ℝ}

theorem Regular.tilt (u : Regular x t μ) (v : Regular y t μ) :
    ContinuousAt (fun s => (x s).tilt (y s)) t := by
  exact (u.dy.continuousAt.add v.dy.continuousAt).div
    ((u.cont.mul v.cont).mul (u.cont.add v.cont))
    (mul_ne_zero (mul_ne_zero u.box.positive.ne' v.box.positive.ne')
      (add_pos u.box.positive v.box.positive).ne')

set_option maxHeartbeats 2150000
theorem Regular.coefficients (u : Regular x t μ) (v : Regular y t μ)
    (l : Chain.Vector) (i : ℕ) (hi : i<13) :
    ContinuousAt (fun s => (x s).rows (y s) l i) t := by
  have r := u.tilt v
  have p := u.cont.inv₀ u.box.positive.ne'
  have k := u.dk.continuousAt
  have j := v.dk.continuousAt
  have n := v.dv.continuousAt
  have s := v.dw.continuousAt
  have o := v.du.continuousAt
  have a := v.da.continuousAt
  have b := v.db.continuousAt
  have f : ContinuousAt (fun s => (x s).error (y s) l) t :=
    (p.mul ((k.mul continuousAt_const).add (s.mul continuousAt_const))).add
      ((r.mul (a.add (j.mul s))).mul continuousAt_const)
  match i with
  | 0 => exact continuousAt_const
  | 1 => exact (p.mul continuousAt_const).add ((r.mul n).mul continuousAt_const)
  | 2 =>
    have g : ContinuousAt (fun s => (x s).cubic (y s)) t :=
      (((k.pow 2).add (k.mul j)).add (j.pow 2)).mul continuousAt_const
    exact (p.mul (continuousAt_const.sub (g.mul continuousAt_const))).add
      ((r.mul v.second.continuousAt).mul continuousAt_const)
  | 3 =>
    exact (p.mul (continuousAt_const.sub (o.mul continuousAt_const))).add
      ((r.mul (b.sub (j.mul o))).mul continuousAt_const)
  | 4 => exact (p.mul continuousAt_const).neg.sub (k.mul f)
  | i+5 =>
    have c := (u.evolves.jets (i+1) (by omega)).continuousAt
    have d : ContinuousAt (fun s => (x s).advance l i) t := by
      by_cases h : i=7
      · have j₀ := u.evolves.dk.continuousAt
        have j₁ := u.evolves.dv.continuousAt
        have j₂ := u.evolves.dr.continuousAt
        have j₃ := u.evolves.dj.continuousAt
        have j₄ := u.evolves.du.continuousAt
        have j₅ := u.evolves.da.continuousAt
        simp only [advance,h,if_true,Data.linear,Data.weight]
        fun_prop
      · simp only [advance,h,if_false];exact continuousAt_const
    exact (p.mul d).add (c.mul f)

end State

end Explicit

end

section

namespace Explicit

namespace State
variable {x y : ℝ → State} {t μ : ℝ}
variable (u : Regular x t μ) (v : Regular y t μ) (e : (x t).Aligned (y t))
include u v e

theorem Regular.along :
    HasDerivAt (fun s => (x s).u-(y s).u)
      (μ*((x t).h⁻¹*((x t).a-(y t).a)+(x t).error (y t) ((x t).values (y t)))) t := by
  apply (u.du.fun_sub v.du).congr_deriv
  have r := e.reciprocal u.box v.box
  simp only [error,values,p]
  linear_combination μ * ((y t).a+(y t).k*(y t).w) * r

theorem Regular.lower (i : ℕ) (h : i<5) :
    HasDerivAt (fun s => (x s).values (y s) i)
      (μ*(x t).rows (y t) ((x t).values (y t)) i) t := by
  have r := e.reciprocal u.box v.box
  interval_cases i
  · apply (u.dy.fun_sub v.dy).congr_deriv
    simp only [rows,values]
    ring
  · apply (u.dk.fun_sub v.dk).congr_deriv
    simp only [rows,values]
    linear_combination μ * (y t).v * r
  · apply (u.dv.fun_sub v.dv).congr_deriv
    simp only [rows,values,cubic,State.second]
    linear_combination μ * (-(y t).w-(y t).k^3/2) * r
  · apply (u.dw.fun_sub v.dw).congr_deriv
    simp only [rows,values,q]
    linear_combination μ * ((y t).b-(y t).k*(y t).u) * r
  · apply ((u.db.fun_sub v.db).fun_sub (u.dk.fun_mul (u.along v e))).congr_deriv
    simp only [rows,values,Data.response,Data.jet,data]
    ring

theorem Regular.upper (i : ℕ) (h : i<8) :
    HasDerivAt (fun s => (x s).values (y s) (i+5))
      (μ*(x t).rows (y t) ((x t).values (y t)) (i+5)) t := by
  have g := u.evolves
  have d := ((g.jets (i+1) (by omega)).fun_mul (u.along v e)).fun_add
    (((g.jets i (by omega)).const_mul ((i:ℝ)+1)).fun_mul (u.da.fun_sub v.da))
  apply d.congr_deriv
  rw [rows,ahead,Data.response]
  push_cast
  ring

theorem Regular.rate (i : ℕ) (h : i<13) :
    HasDerivAt (fun s => (x s).values (y s) i)
      (μ*(x t).rows (y t) ((x t).values (y t)) i) t := by
  rcases lt_or_ge i 5 with p|p
  · exact u.lower v e i p
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.add_comm]
  exact u.upper v e l (by omega)

end State

end Explicit

end

section

namespace Explicit

namespace State
variable {x y : ℝ → State} {μ a b : ℝ}

theorem law (u : ∀ t∈Icc a b, Regular x t μ)
    (v : ∀ t∈Icc a b, Regular y t μ) (p : 0<μ) :
    Chain.Law 13 a b (μ*(5/4)) (field x y μ) := by
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · intro t _ l r c i _
    simp only [field,linearity]
    ring
  · intro l i hi s hs
    exact (continuousAt_const.mul ((u s hs).coefficients (v s hs) l i hi)).continuousWithinAt
  · intro t ht l M m w i hi
    rw [field,abs_mul,abs_of_pos p,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((u t ht).box.bound (v t ht).box m w i hi) p.le
  · intro t ht l i hi h
    simpa only [field,mul_eq_zero,p.ne',false_or] using
      ((x t).links (y t) (u t ht).box l i hi h)

end State

end Explicit

end

end ClosedSimilarity.ShapeMoments.Contact
