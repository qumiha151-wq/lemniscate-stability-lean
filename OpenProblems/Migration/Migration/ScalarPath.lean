import Migration.ScalarIntegrals

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate PhysicalModes ProjectedAngle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- First-kind Chebyshev polynomials, evaluated by a recurrence valid on
the entire real line, including at the ends of the time panel. -/
def pathCheb : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun u => u
  | n+2 => fun u => 2*u*pathCheb (n+1) u - pathCheb n u

theorem pathCheb_cos (n : ℕ) (x : ℝ) : pathCheb n (Real.cos x) = Real.cos ((n:ℝ)*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathCheb]
  | one => simp [pathCheb]
  | more n a b =>
    simp only [pathCheb,a,b]
    rw [show (n:ℝ)*x = ((n+1:ℕ):ℝ)*x - x by push_cast; ring,
      show ((n+2:ℕ):ℝ)*x = ((n+1:ℕ):ℝ)*x + x by push_cast; ring,
      Real.cos_sub,Real.cos_add]
    ring

private theorem smooth_cheb (n : ℕ) : ContDiff ℝ ∞ (pathCheb n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact contDiff_id
  | more n a b => exact ((contDiff_const.mul contDiff_id).mul b).sub a

private theorem neg_cheb (n : ℕ) :
    pathCheb n (-1) = if n % 2 = 0 then 1 else -1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n a b =>
    simp only [pathCheb,a,b]
    split_ifs <;> first | omega | norm_num

/-- Tail row j stores degree j+2, with its affine interpolant removed. -/
def pathWeight (j : ℕ) (u : ℝ) := pathCheb (j+2) u - (if j % 2 = 0 then 1 else u)

theorem pathWeight_end (j : ℕ) : pathWeight j (-1) = 0 := by
  rw [pathWeight,neg_cheb,show (j+2)%2 = j%2 by omega,sub_self]

theorem pathWeight_start (j : ℕ) : pathWeight j 1 = 0 := by
  have h : pathCheb (j+2) 1 = 1 := by simpa using pathCheb_cos (j+2) 0
  simp [pathWeight,h]

private theorem smooth_weight (j : ℕ) : ContDiff ℝ ∞ (pathWeight j) := by
  unfold pathWeight
  by_cases h : j%2 = 0
  · simp only [h,if_true]
    exact (smooth_cheb _).sub contDiff_const
  · simp only [h,if_false]
    exact (smooth_cheb _).sub contDiff_id

/-- In reverse panel time s, the stored left endpoint a occurs at s=h
and the right endpoint b at s=0. All tail rows are in ascending degree. -/
def path (h : ℝ) (a b : ℝ → ℝ) (tail : List (ℝ → ℝ)) (s x : ℝ) : ℝ :=
  (s/h) * a x + (1-s/h) * b x +
    ∑ j : Fin tail.length, pathWeight j.val (1-2*s/h) * tail.get j x

theorem path_zero (h : ℝ) (a b : ℝ → ℝ) (tail : List (ℝ → ℝ)) :
    path h a b tail 0 = b := by
  funext x
  simp [path,pathWeight_start]

theorem path_end {h : ℝ} (hh : 0 < h) (a b : ℝ → ℝ) (tail : List (ℝ → ℝ)) :
    path h a b tail h = a := by
  funext x
  have e : 1 - 2*h/h = -1 := by rw [mul_div_cancel_right₀ _ hh.ne']; norm_num
  simp [path,e,div_self hh.ne',pathWeight_end]

variable {a b : ℝ → ℝ} {tail : List (ℝ → ℝ)}

theorem path_smooth (h : ℝ) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (st : ∀ g ∈ tail, ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Function.uncurry (path h a b tail)) := by
  have z : ContDiff ℝ ∞ (fun u : ℝ × ℝ => 1-2*u.1/h) := by
    exact contDiff_const.sub ((contDiff_const.mul contDiff_fst).div_const _)
  have v : ContDiff ℝ ∞ (fun u : ℝ × ℝ => u.1/h) := contDiff_fst.div_const _
  refine ((v.mul (sa.comp contDiff_snd)).add
    ((contDiff_const.sub v).mul (sb.comp contDiff_snd))).add ?_
  apply ContDiff.sum (f := fun j : Fin tail.length => fun u : ℝ × ℝ =>
    pathWeight j.val (1-2*u.1/h) * tail.get j u.2)
  intro j _
  exact ((smooth_weight _).comp z).mul ((st _ (List.get_mem _ j)).comp contDiff_snd)

theorem path_periodic (h : ℝ) (pa : Function.Periodic a period) (pb : Function.Periodic b period)
    (pt : ∀ g ∈ tail, Function.Periodic g period) (s : ℝ) :
    Function.Periodic (path h a b tail s) period := by
  intro x
  rw [path,path,pa x,pb x]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (pt _ (List.get_mem _ j) x)

theorem nc_of_centre (f : ℝ → ℝ → ℝ) (s : ℝ) (small : ‖centreDir f s‖ < 1) :
    ∃ x y, f s x ≠ f s y := by
  by_contra! eq
  have e := centre_avg f s
  simp_rw [fun x => eq x 0] at e
  rw [intervalIntegral.integral_const,sub_zero,Complex.real_smul] at e
  rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr period_pos.ne') e,unit_direction] at small
  exact lt_irrefl _ small

def path_piece {h : ℝ} (hh : 0 < h) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (st : ∀ g ∈ tail, ContDiff ℝ ∞ g)
    (pa : Function.Periodic a period) (pb : Function.Periodic b period)
    (pt : ∀ g ∈ tail, Function.Periodic g period)
    (nc : ∀ s ∈ Icc 0 h, ∃ x y, path h a b tail s x ≠ path h a b tail s y) : AngularPiece :=
  ⟨h,path h a b tail,hh,path_smooth h sa sb st,path_periodic h pa pb pt,nc⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.pathCheb_cos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.path_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.path_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.path_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.path_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.nc_of_centre
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.path_piece
