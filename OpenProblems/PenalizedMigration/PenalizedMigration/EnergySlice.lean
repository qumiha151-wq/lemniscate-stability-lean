import PenalizedMigration.EnergyPair

/-! The scalar angle equation, length, and vertical centre of arclength.
The independent spatial variable goes once around a unit circle.
The time variable is the integral of L⁻⁴ against physical time. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

theorem continuous_prim {f : ℝ → ℝ} (hf : Continuous f) : Continuous (prim f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt

structure Slice where
  q : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  L : ℝ
  c : ℝ
  μ : ℝ
  dq : ∀ x, HasDerivAt q (u x) x
  du : ∀ x, HasDerivAt u (v x) x
  cv : Continuous v

namespace Slice

variable (X : Slice)
theorem cq : Continuous X.q := continuous_iff_continuousAt.mpr fun x => (X.dq x).continuousAt
theorem cu : Continuous X.u := continuous_iff_continuousAt.mpr fun x => (X.du x).continuousAt

def M := X.μ * X.L^2
def pot (x : ℝ) := X.M * X.u x ^ 2 - (1/2:ℝ) * (X.u x ^ 2)^2
def cum (x : ℝ) := prim (fun t => X.v t ^ 2) x + prim X.pot x
def P (x : ℝ) := X.cum x - x * X.cum 1
def coeff (x : ℝ) := X.M - (5/2:ℝ) * X.u x ^ 2
def N (x : ℝ) := X.coeff x * X.v x + X.u x * X.P x
def rate := -(X.L * X.cum 1)
def density (x : ℝ) := X.L * ((1/2:ℝ) * (X.u x ^ 2 * X.u x) * cos (X.q x) +
    X.P x * sin (X.q x))
def drift := av X.density
def height (x : ℝ) :=
  X.c + (prim (fun y => X.L * sin (X.q y)) x -
    av (prim (fun y => X.L * sin (X.q y))))

theorem cpot : Continuous X.pot :=
  (continuous_const.mul (X.cu.pow 2)).sub (continuous_const.mul ((X.cu.pow 2).pow 2))
theorem ccum : Continuous X.cum :=
  (continuous_prim (f := fun t => X.v t ^ 2) (X.cv.pow 2)).add (continuous_prim X.cpot)
theorem cP : Continuous X.P := X.ccum.sub (continuous_id.mul continuous_const)
theorem cN : Continuous X.N :=
  ((continuous_const.sub (continuous_const.mul (X.cu.pow 2))).mul X.cv).add (X.cu.mul X.cP)
theorem cdensity : Continuous X.density :=
  continuous_const.mul (((continuous_const.mul ((X.cu.pow 2).mul X.cu)).mul (Real.continuous_cos.comp X.cq)).add
    (X.cP.mul (Real.continuous_sin.comp X.cq)))

end Slice

/-- Only the reference curve needs pointwise control of the second derivative. -/
structure Reference (R : ℝ) (Y : Slice) : Prop where
  pos : 0 ≤ R
  free : Y.μ = 0
  len : |Y.L| ≤ R
  slope : ∀ x ∈ Icc (0:ℝ) 1, |Y.u x| ≤ R
  accel : ∀ x ∈ Icc (0:ℝ) 1, |Y.v x| ≤ R

def energy (X Y : Slice) : ℝ :=
  (X.μ-Y.μ)^2 + (X.L-Y.L)^2 + (X.c-Y.c)^2 +
  (av X.q - av Y.q)^2 + mass (fun t => X.v t - Y.v t)

def Matched (X Y : Slice) := X.q 1 - Y.q 1 = X.q 0 - Y.q 0

structure Near (R r : ℝ) (X Y : Slice)  : Prop extends Reference R Y where
  small : r ≤ 1
  nonneg : 0 ≤ r
  bound : energy X Y ≤ r^2
  turning : Matched X Y

namespace Near

variable {R r : ℝ} {X Y : Slice} {x : ℝ}

theorem parts (h : Near R r X Y) :
    |X.μ - Y.μ| ≤ r ∧ |X.L - Y.L| ≤ r ∧ |X.c - Y.c| ≤ r ∧
    |av X.q - av Y.q| ≤ r ∧ mass (fun t => X.v t - Y.v t) ≤ r^2 := by
  have hi := h.bound
  unfold energy at hi
  have hp := mass_pos (fun t => X.v t - Y.v t)
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | apply le_of_sq_le_sq _ h.nonneg; rw [sq_abs]; nlinarith
    | nlinarith

theorem angles (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    |X.u x - Y.u x| ≤ r ∧ |X.q x - Y.q x| ≤ 2*r :=
  two_derivatives (f := fun t => X.q t - Y.q t) (g := fun t => X.u t - Y.u t)
    (v := fun t => X.v t - Y.v t) (X.cq.sub Y.cq) (X.cu.sub Y.cu) (X.cv.sub Y.cv)
    (fun t => (X.dq t).sub (Y.dq t)) (fun t => (X.du t).sub (Y.du t))
    h.turning h.nonneg h.parts.2.2.2.2 (by rw [av_sub X.cq Y.cq]; exact h.parts.2.2.2.1) hx

theorem lenPair (h : Near R r X Y) : Pair r (R+1) X.L Y.L :=
  Pair.of_diff (by rw [one_mul]; exact h.parts.2.1) h.len h.nonneg h.small zero_le_one

theorem slopePair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r (R+1) (X.u x) (Y.u x) :=
  Pair.of_diff (by rw [one_mul]; exact (h.angles hx).1) (h.slope _ hx)
    h.nonneg h.small zero_le_one

theorem sinPair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r 2 (sin (X.q x)) (sin (Y.q x)) :=
  ⟨(abs_sin_le_one _).trans (by norm_num),(abs_sin_le_one _).trans (by norm_num),
    (abs_sin_sub_sin_le ..).trans (h.angles hx).2⟩

theorem cosPair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r 2 (cos (X.q x)) (cos (Y.q x)) :=
  ⟨(abs_cos_le_one _).trans (by norm_num),(abs_cos_le_one _).trans (by norm_num),
    (abs_cos_sub_cos_le ..).trans (h.angles hx).2⟩

def squareK (R : ℝ) := prodK (R+1) (R+1)
def scaledK (R : ℝ) := prodK 1 (squareK R)
def potentialK (R : ℝ) := prodK (scaledK R) (squareK R) +
  prodK 1 (prodK (squareK R) (squareK R))
def cumulativeK (R : ℝ) := quadK R + potentialK R
def fieldK (R : ℝ) := cumulativeK R + prodK 1 (cumulativeK R)
def rateK (R : ℝ) := prodK (R+1) (cumulativeK R)
def densityK (R : ℝ) := prodK (R+1)
  (prodK (prodK 1 (prodK (squareK R) (R+1))) 2 + prodK (fieldK R) 2)

theorem scaledPair (h : Near R r X Y) : Pair r (scaledK R) X.M Y.M := by
  have pm : Pair r 1 X.μ Y.μ := by
    have hi := h.parts.1
    rw [h.free,sub_zero] at hi
    rw [h.free]
    exact ⟨hi.trans h.small,by norm_num,by simpa only [sub_zero,one_mul] using hi⟩
  exact pm.mul h.lenPair.sq

theorem potPair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r (potentialK R) (X.pot x) (Y.pot x) :=
  let u := (h.slopePair hx).sq
  (h.scaledPair.mul u).sub ((Pair.same h.nonneg (by norm_num : |(1/2:ℝ)| ≤ 1)).mul u.sq)

theorem cumPair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r (cumulativeK R) (X.cum x) (Y.cum x) :=
  (Pair.massPrim X.cv Y.cv h.pos h.accel h.nonneg h.small h.parts.2.2.2.2 hx).add
    (Pair.integrate X.cpot Y.cpot (fun _ => h.potPair) hx)

theorem fieldPair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r (fieldK R) (X.P x) (Y.P x) :=
  (h.cumPair hx).sub ((Pair.same h.nonneg (by rw [abs_of_nonneg hx.1]; exact hx.2 :
    |x| ≤ 1)).mul (h.cumPair ⟨zero_le_one,le_rfl⟩))

theorem ratePair (h : Near R r X Y) : Pair r (rateK R) X.rate Y.rate :=
  (h.lenPair.mul (h.cumPair ⟨zero_le_one,le_rfl⟩)).neg

theorem densityPair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r (densityK R) (X.density x) (Y.density x) :=
  let u := h.slopePair hx
  h.lenPair.mul ((((Pair.same h.nonneg (by norm_num : |(1/2:ℝ)| ≤ 1)).mul
    (u.sq.mul u)).mul (h.cosPair hx)).add ((h.fieldPair hx).mul (h.sinPair hx)))

theorem driftPair (h : Near R r X Y) : Pair r (densityK R) X.drift Y.drift :=
  Pair.integrate X.cdensity Y.cdensity (fun _ => h.densityPair) ⟨zero_le_one,le_rfl⟩

end Near

end PenalizedMigration.AngleEnergy
