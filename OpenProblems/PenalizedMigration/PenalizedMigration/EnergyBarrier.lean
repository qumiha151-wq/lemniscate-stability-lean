import PenalizedMigration.EnergyWeak
import Mathlib.Analysis.ODE.Gronwall

/-! A single first-contact barrier propagates all errors. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

open Near
namespace Path

def speedK (R : ℝ) := 3 + (rateK R)^2 + (densityK R)^2 + 2*remK R

theorem speedK_pos (R : ℝ) : 0 < speedK R := by
  unfold speedK remK
  positivity

theorem bilinear {x y r k : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ k*r) :
    2*x*y ≤ r^2 + k^2*r^2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hj := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hi hj
  nlinarith [sq_nonneg (x-y)]

variable {X Y : Path} {t R T : ℝ}

theorem growth_bound (p : X.Law t) (q : Y.Law t)
    (ref : Reference R (Y.atTime t)) (hm : Matched (X.atTime t) (Y.atTime t))
    (hs : X.err Y t ≤ 1) : X.growth Y t ≤ speedK R * X.err Y t := by
  let r := √(X.err Y t)
  have he : 0 ≤ X.err Y t := by
    unfold err energy
    exact add_nonneg (by positivity) (mass_pos _)
  have hr : r^2 = X.err Y t := Real.sq_sqrt he
  have h : Near R r (X.atTime t) (Y.atTime t) :=
    ⟨ref, Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using hs⟩,
      Real.sqrt_nonneg _,hr.ge,hm⟩
  have dL := bilinear h.parts.2.1 h.ratePair.diff
  have dc := bilinear h.parts.2.2.1 h.driftPair.diff
  have dm := h.massRemainder
  have dw := av_sq (f := fun x => (X.atTime t).N x - (Y.atTime t).N x)
    ((X.atTime t).cN.sub (Y.atTime t).cN)
  rw [av_sub (X.atTime t).cN (Y.atTime t).cN] at dw
  have dq := pow_le_pow_left₀ (abs_nonneg _) h.parts.2.2.2.1 2
  rw [sq_abs] at dq
  have dy := sq_nonneg ((av (X.atTime t).q - av (Y.atTime t).q) -
    (av (X.atTime t).N - av (Y.atTime t).N))
  rw [growth,p.length,q.length,p.height,q.height,p.mean,q.mean,speedK,← hr]
  linarith only [dL,dc,dm,dw,dq,dy,cross_bound p q]

/-- A comparison on the common native interval, requiring no bound on
the higher derivatives of the perturbed curve. -/
structure Comparison (X Y : Path) (R T : ℝ) : Prop where
  free : ∀ t ∈ Icc (0:ℝ) T, Reference R (Y.atTime t)
  sameTurn : ∀ t ∈ Icc (0:ℝ) T, Matched (X.atTime t) (Y.atTime t)
  perturbedLaw : ∀ t ∈ Ico (0:ℝ) T, Nonempty (X.Law t)
  freeLaw : ∀ t ∈ Ico (0:ℝ) T, Nonempty (Y.Law t)

def barrier (R T s t : ℝ) := s^2 * Real.exp ((speedK R + 1) * (t-T))

theorem compare (H : Comparison X Y R T) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (start : X.err Y 0 ≤ barrier R T s 0) (ht : t ∈ Icc (0:ℝ) T) :
    X.err Y t ≤ s^2 := by
  have d : ∀ x, HasDerivAt (barrier R T s) ((speedK R + 1) * barrier R T s x) x := by
    intro x
    apply ((((hasDerivAt_id' x).sub_const T).const_mul (speedK R+1)).exp.const_mul (s^2)).congr_deriv
    unfold barrier
    ring
  have bd : ∀ x ≤ T, barrier R T s x ≤ s^2 := by
    intro x hx
    unfold barrier
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [speedK_pos R]) (sub_nonpos.mpr hx))
  refine le_trans (image_le_of_deriv_right_lt_deriv_boundary
    (f := X.err Y) (f' := X.growth Y) (B := barrier R T s)
    (B' := fun x => (speedK R + 1) * barrier R T s x)
    (X.cerr Y).continuousOn (fun x _ => (X.derr Y x).hasDerivWithinAt)
    start d ?_ ht) (bd t ht.2)
  intro x hx hx'
  have hxT : x ∈ Icc (0:ℝ) T := ⟨hx.1,hx.2.le⟩
  have small : X.err Y x ≤ 1 := hx'.le.trans
    ((bd x hx.2.le).trans (by nlinarith))
  obtain ⟨p⟩ := H.perturbedLaw x hx
  obtain ⟨q⟩ := H.freeLaw x hx
  have h := growth_bound p q (H.free x hxT) (H.sameTurn x hxT) small
  rw [hx'] at h
  have hp : 0 < barrier R T s x := by unfold barrier; positivity
  linarith only [h,hp]

end Path

end PenalizedMigration.AngleEnergy
