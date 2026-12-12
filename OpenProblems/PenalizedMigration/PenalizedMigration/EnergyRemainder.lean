import PenalizedMigration.EnergySlice

/-! The nonlocal remainder is locally Lipschitz from H² to L².
The reconstructed height obeys a simultaneous uniform bound. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

namespace Near

variable {R r : ℝ} {X Y : Slice} {x : ℝ}

def coefK (R : ℝ) := scaledK R + prodK 3 (squareK R)
def offsetK (R : ℝ) := coefK R * R + prodK (R+1) (fieldK R)
def remK (R : ℝ) := 2*(coefK R)^2 + 2*(offsetK R)^2
def heightK (R : ℝ) := 1 + (prodK (R+1) 2 + prodK (R+1) 2)

theorem coeffPair (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    Pair r (coefK R) (X.coeff x) (Y.coeff x) :=
  h.scaledPair.sub ((Pair.same h.nonneg (by norm_num : |(5/2:ℝ)| ≤ 3)).mul
    (h.slopePair hx).sq)

theorem remainder (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    |X.N x - Y.N x| ≤ coefK R * |X.v x - Y.v x| + offsetK R * r := by
  have p := h.coeffPair hx
  have q := (h.slopePair hx).mul (h.fieldPair hx)
  have hp := mul_le_mul p.left (le_refl |X.v x - Y.v x|) (abs_nonneg _) p.pos
  have hq := mul_le_mul (h.accel x hx) p.diff (abs_nonneg _) h.pos
  rw [show X.N x - Y.N x = X.coeff x * (X.v x - Y.v x) +
    (Y.v x * (X.coeff x - Y.coeff x) + (X.u x * X.P x - Y.u x * Y.P x)) by
      unfold Slice.N; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans ?_))
  · rw [abs_mul]
    exact hp
  · rw [abs_mul]
    unfold offsetK
    linarith only [hq, q.diff]

theorem massRemainder (h : Near R r X Y) :
    mass (fun x => X.N x - Y.N x) ≤ remK R * r^2 := by
  let d := fun x => X.v x - Y.v x
  have hd : Continuous d := X.cv.sub Y.cv
  have hi : ∀ x ∈ Icc (0:ℝ) 1, (X.N x - Y.N x)^2 ≤
      2*(coefK R)^2 * d x ^ 2 + 2*(offsetK R)^2 * r^2 := by
    intro x hx
    have hj := pow_le_pow_left₀ (abs_nonneg _) (h.remainder hx) 2
    rw [sq_abs] at hj
    change (X.N x - Y.N x)^2 ≤ (coefK R * |d x| + offsetK R*r)^2 at hj
    refine hj.trans ?_
    have hv := sq_nonneg (coefK R * |d x| - offsetK R * r)
    have he : |d x|^2 = d x ^ 2 := sq_abs _
    nlinarith only [hv,congrArg (fun t => 2 * (coefK R)^2 * t) he]
  have hm : av (fun x => d x ^ 2) ≤ r^2 := h.parts.2.2.2.2
  refine (av_mono (g := fun x => 2*(coefK R)^2 * d x ^ 2 + 2*(offsetK R)^2 * r^2)
    ((X.cN.sub Y.cN).pow 2) ((continuous_const.mul (hd.pow 2)).add continuous_const) hi).trans ?_
  rw [av_add (f := fun x => 2*(coefK R)^2 * d x ^ 2)
    (continuous_const.mul (hd.pow 2)) continuous_const, av_scale, av_const, remK, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl

theorem height_error (h : Near R r X Y) (hx : x ∈ Icc (0:ℝ) 1) :
    |X.height x - Y.height x| ≤ heightK R * r := by
  let f := fun (Z : Slice) (t : ℝ) => Z.L * sin (Z.q t)
  have hf : ∀ Z, Continuous (f Z) :=
    fun Z => continuous_const.mul (Real.continuous_sin.comp Z.cq)
  have hi : ∀ t ∈ Icc (0:ℝ) 1,
      Pair r (prodK (R+1) 2) (prim (f X) t) (prim (f Y) t) :=
    fun _ ht => Pair.integrate (hf X) (hf Y) (fun _ hv => h.lenPair.mul (h.sinPair hv)) ht
  have hi' := Pair.integrate (continuous_prim (hf X)) (continuous_prim (hf Y)) hi
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have hp := ((hi _ hx).sub hi').diff
  change |X.c + (prim (f X) x - prim (prim (f X)) 1) -
    (Y.c + (prim (f Y) x - prim (prim (f Y)) 1))| ≤ _
  rw [add_sub_add_comm, heightK, add_mul, one_mul]
  exact (abs_add_le _ _).trans (add_le_add h.parts.2.2.1 hp)

end Near

end PenalizedMigration.AngleEnergy
