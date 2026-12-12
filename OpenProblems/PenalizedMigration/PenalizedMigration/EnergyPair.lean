import PenalizedMigration.EnergyInterval

/-! Algebra of pairs of values with a shared error parameter. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

/-- Both values are bounded by A and the difference is bounded by A r. -/
structure Pair (r A x y : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  diff : |x-y| ≤ A*r

variable {r A B x y z w : ℝ}

theorem Pair.pos (p : Pair r A x y) : 0 ≤ A := (abs_nonneg _).trans p.left

theorem Pair.of_diff (h : |x-y| ≤ B*r) (ha : |y| ≤ A)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hb : 0 ≤ B) : Pair r (A+B) x y := by
  have hp := (abs_nonneg _).trans ha
  exact ⟨by linarith [abs_sub_abs_le_abs_sub x y,mul_le_of_le_one_right hb hr'],
    by linarith,h.trans (mul_le_mul_of_nonneg_right (by linarith) hr)⟩

theorem Pair.same (hr : 0 ≤ r) (h : |x| ≤ A) : Pair r A x x :=
  ⟨h,h,by rw [sub_self,abs_zero]; exact mul_nonneg ((abs_nonneg _).trans h) hr⟩

theorem Pair.add (p : Pair r A x y) (q : Pair r B z w) :
    Pair r (A+B) (x+z) (y+w) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add p.left q.left),
    (abs_add_le _ _).trans (add_le_add p.right q.right),?_⟩
  rw [show x+z-(y+w)=(x-y)+(z-w) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add p.diff q.diff)

theorem Pair.neg (p : Pair r A x y) : Pair r A (-x) (-y) := by
  refine ⟨by simpa using p.left,by simpa using p.right,?_⟩
  rw [show -x - -y = -(x-y) by ring, abs_neg]
  exact p.diff

theorem Pair.sub (p : Pair r A x y) (q : Pair r B z w) :
    Pair r (A+B) (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

def prodK (A B : ℝ) := 2*A*B

theorem Pair.mul (p : Pair r A x y) (q : Pair r B z w) :
    Pair r (prodK A B) (x*z) (y*w) := by
  have aux : A*B ≤ prodK A B := by unfold prodK; linarith [mul_nonneg p.pos q.pos]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul p.left q.left (abs_nonneg _) p.pos).trans aux
  · rw [abs_mul]
    exact (mul_le_mul p.right q.right (abs_nonneg _) p.pos).trans aux
  rw [show x*z-y*w=x*(z-w)+(x-y)*w by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have m := mul_le_mul p.left q.diff (abs_nonneg _) p.pos
  have n := mul_le_mul q.right p.diff (abs_nonneg _) q.pos
  unfold prodK
  linarith only [m,n]

theorem Pair.sq (p : Pair r A x y) : Pair r (prodK A A) (x^2) (y^2) := by
  simpa only [pow_two] using p.mul p

abbrev prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

variable {f g : ℝ → ℝ} {a : ℝ}

theorem prim_bound (hf : Continuous f) (ha : a ∈ Icc (0:ℝ) 1)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ A) : |prim f a| ≤ A :=
  (sub_integral_bound hf le_rfl ha.1 ha.2).trans
    ((av_mono hf.abs continuous_const h).trans_eq (av_const A))

theorem Pair.integrate (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, Pair r A (f x) (g x)) (ha : a ∈ Icc (0:ℝ) 1) :
    Pair r A (prim f a) (prim g a) := by
  refine ⟨prim_bound hf ha (fun x hx => (h x hx).left),
    prim_bound hg ha (fun x hx => (h x hx).right),?_⟩
  rw [AngleEnergy.prim, AngleEnergy.prim,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
  exact prim_bound (f := fun x => f x - g x) (hf.sub hg) ha (fun x hx => (h x hx).diff)

def quadK (B : ℝ) := B^2 + (2*B+1)

theorem Pair.massPrim (hf : Continuous f) (hg : Continuous g)
    (hB : 0 ≤ B) (hb : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ B)
    (hr : 0 ≤ r) (hs : r ≤ 1) (hm : mass (fun x => f x - g x) ≤ r^2)
    (ha : a ∈ Icc (0:ℝ) 1) :
    Pair r (quadK B) (prim (fun x => f x ^ 2) a) (prim (fun x => g x ^ 2) a) := by
  apply Pair.of_diff (B := 2*B+1) _ _ hr hs (by positivity)
  · let d := fun x => f x - g x
    have hd : Continuous d := hf.sub hg
    have h1 := av_abs_of_mass hd hr hm
    have h2 : av (fun x => d x ^ 2) ≤ r^2 := hm
    unfold AngleEnergy.prim
    rw [← intervalIntegral.integral_sub (f := fun x => f x^2) (g := fun x => g x^2)
      ((hf.pow 2).intervalIntegrable ..)
      ((hg.pow 2).intervalIntegrable ..)]
    refine (sub_integral_bound (f := fun x => f x^2-g x^2)
      ((hf.pow 2).sub (hg.pow 2)) le_rfl ha.1 ha.2).trans ?_
    have aux : ∀ x ∈ Icc (0:ℝ) 1, |f x^2-g x^2| ≤
        2*B*|d x| + d x ^ 2 := by
      intro x hx
      rw [show f x^2-g x^2 = 2*g x*d x + d x^2 by unfold d; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg (sq_nonneg (d x))]
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x hx)
        (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)) le_rfl
    refine (av_mono (f := fun x => |f x^2 - g x^2|) (g := fun x => 2*B*|d x| + d x^2)
      ((hf.pow 2).sub (hg.pow 2)).abs ((continuous_const.mul hd.abs).add (hd.pow 2)) aux).trans ?_
    rw [av_add (f := fun x => 2*B*|d x|) (g := fun x => d x ^ 2)
      (continuous_const.mul hd.abs) (hd.pow 2), av_scale]
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*B),h2,
      mul_le_of_le_one_right hr hs]
  · apply prim_bound (hg.pow 2) ha
    intro x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hb x hx).trans (le_abs_self _))

end PenalizedMigration.AngleEnergy
