import SolitonClassification.Spiral.SharpRotation

/-! # A strictly increasing position coordinate near the center -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

namespace Frame
variable {u : ℝ → Vector4} {v : Vector4}

/-- Longitudinal coordinate of the original position, up to the positive
factor squared modulus of the generator. -/
def eta (b : ℝ) (v : Vector4) := along v+b*across v
def driver (a b : ℝ) (v : Vector4) :=
  a*(1+b^2)-v 2*(across v-b*along v)/mag v
def advance (a b : ℝ) (v : Vector4) := shape v^2/2*driver a b v

theorem deta (e : Solves (driven a (a*b)) u) (p : 0<mag (u s)) :
    HasDerivAt (fun x => eta b (u x)) (advance a b (u s)) s := by
  have h := moving e p
  apply (h.dX.add (h.dY.const_mul b)).congr_deriv
  rw [normal p,root_sq]
  unfold advance driver longitudinal lateral
  ring

theorem driver_pos (j : |b| ≤ 1) (p : 0<mag v) (h : 2*lengthSq v < a*mag v) :
    0 < driver a b v := by
  have l := norm_sq p
  have m : b^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg b) j 2
  have k := mul_le_mul_of_nonneg_right m (sq_nonneg (along v))
  have f : v 2^2 ≤ lengthSq v := le_add_of_nonneg_right (sq_nonneg (v 3))
  have g : v 2*(across v-b*along v) ≤ 2*lengthSq v := by
    nlinarith only [l,k,f,sq_nonneg (v 2),sq_nonneg (v 2-across v),sq_nonneg (v 2+b*along v)]
  unfold driver
  apply sub_pos.mpr
  rw [div_lt_iff₀ p]
  have r : 0 ≤ lengthSq v := le_trans (sq_nonneg _) f
  nlinarith only [g,h,r,mul_nonneg (sq_nonneg b) (show 0≤a*mag v by linarith only [r,h])]

theorem improved (j : |b| ≤ 1) (p : 0<mag v) (h : 2*lengthSq v < a*mag v) :
    0 ≤ advance a b v ∧ (advance a b v = 0 → v 0=0) := by
  have l := driver_pos j p h
  refine ⟨mul_nonneg (by positivity) l.le,fun w => ?_⟩
  have r := (mul_eq_zero.mp w).resolve_right l.ne'
  have m := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp r).resolve_right (by norm_num))
  exact (div_eq_zero_iff.mp m).resolve_right (positive p).ne'

end Frame

end

/-! ## Strict longitudinal increase including through the inflections -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

namespace Frame
variable {u : ℝ → Vector4} {v : Vector4}

/-- At an isolated inflection the longitudinal speed may vanish. A whole
interval of zero speed would force both curvature and its derivative to vanish. -/
theorem increasing (e : Solves (driven a (a*b)) u) (j : |b|≤1)
    (h : s<t) (p : ∀ x ∈ Icc s t, 0<mag (u x))
    (r : ∀ x ∈ Icc s t, 2*lengthSq (u x)<a*mag (u x)) :
    eta b (u s)<eta b (u t) := by
  let f := fun x => eta b (u x)
  have l (x) (i : x ∈ Icc s t) : HasDerivAt f (advance a b (u x)) x := deta e (p x i)
  have w : MonotoneOn f (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
    · exact fun x i => (l x i).continuousAt.continuousWithinAt
    · exact fun x i => (l x (interior_subset i)).differentiableAt.differentiableWithinAt
    · intro x i
      have m := interior_subset i
      rw [(l x m).deriv]
      exact (improved j (p x m) (r x m)).1
  have i : s ∈ Icc s t := left_mem_Icc.mpr h.le
  have k : t ∈ Icc s t := right_mem_Icc.mpr h.le
  by_contra! z
  have f0 (x) (a₀ : x ∈ Icc s t) : f x=f s :=
    le_antisymm ((w a₀ k a₀.2).trans z) (w i a₀ a₀.1)
  have u0 (x) (a₀ : x ∈ Ioo s t) : u x 0=0 := by
    have m := Ioo_subset_Icc_self a₀
    apply (improved j (p x m) (r x m)).2
    have k₀ : HasDerivAt f 0 x :=
      (hasDerivAt_const x (f s)).congr_of_eventuallyEq
        (by filter_upwards [Icc_mem_nhds a₀.1 a₀.2] with y b; exact f0 y b)
    exact (l x m).unique k₀
  obtain ⟨x,m,g⟩ := exists_between h
  have k₁ : HasDerivAt (fun y => u y 0) 0 x :=
    (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds m g] with y b; exact u0 y b)
  have v := (dk e x).unique k₁
  have y := p x ⟨m.le,g.le⟩
  simp [mag,u0 x ⟨m,g⟩,v] at y

end Frame

end

/-! ## A region in which an origin crossing cannot repeat -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

namespace Arc
variable (w : Arc L A q K)

theorem zero_eta (p : 0 < mag (w.zoom (w.fast t))) (h : w.motion.Y t = 0) :
    Frame.eta w.b (w.zoom (w.fast t)) = 0 := by
  have r := Frame.norm_sq p
  rw [w.length_link,w.elapsed_fast,h] at r
  simp only [mul_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at r
  obtain ⟨i,j⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp r
  rw [Frame.eta,sq_eq_zero_iff.mp i,sq_eq_zero_iff.mp j,mul_zero,add_zero]

theorem local_injective (h : s<t)
    (g : ∀ r ∈ Icc s t, 8*‖w.motion.Y r‖^2 < ‖w.motion.W r‖)
    (z : w.motion.Y s=0) (e : w.motion.Y t=0) : False := by
  have lt : w.fast s<w.fast t := mul_lt_mul_of_pos_left h w.fast_pos
  have f (x) (i : x ∈ Icc (w.fast s) (w.fast t)) :
      2*lengthSq (w.zoom x) < w.slow*mag (w.zoom x) := by
    have m : w.elapsed x ∈ Icc s t := by
      constructor
      · exact (w.elapsed_fast s).symm.le.trans (mul_le_mul_of_nonneg_left i.1 w.slow_pos.le)
      · exact (mul_le_mul_of_nonneg_left i.2 w.slow_pos.le).trans (w.elapsed_fast t).le
    rw [w.length_link,w.mag_link,norm_mul]
    refine lt_of_le_of_lt ?_ (g _ m)
    have j := pow_le_pow_left₀ (norm_nonneg _) w.factor_bound 2
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right j (sq_nonneg ‖w.motion.Y (w.elapsed x)‖)]
  have p (x) (i : x ∈ Icc (w.fast s) (w.fast t)) : 0 < mag (w.zoom x) := by
    have y : 0 ≤ 2*lengthSq (w.zoom x) := by unfold lengthSq; positivity
    exact pos_of_mul_pos_right (y.trans_lt (f x i)) w.slow_pos.le
  have u := Frame.increasing w.system w.pitch_one lt p f
  rw [w.zero_eta (p _ (left_mem_Icc.mpr lt.le)) z,w.zero_eta (p _ (right_mem_Icc.mpr lt.le)) e] at u
  exact lt_irrefl _ u

end Arc

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Frame.deta
#print axioms ClosedSimilarity.Limits.Spiral.Frame.driver_pos
#print axioms ClosedSimilarity.Limits.Spiral.Frame.increasing
#print axioms ClosedSimilarity.Limits.Spiral.Arc.local_injective
