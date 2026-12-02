import SolitonClassification.NearSixfoldReturns
import Mathlib.Data.Nat.Prime.Infinite

noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating
set_option backward.isDefEq.respectTransparency false

theorem seam_roots_distance {θ φ : ℝ} {x y : Triple} (hx : x∈box) (hy : y∈box)
    (rx : residual θ x=0) (ry : residual φ y=0) :
    ‖x-y‖ ≤ (28/3:ℝ)*|θ-φ| := by
  let T : Triple → Triple := fun z=>z-B (residual θ z)
  have diff (z : Triple) (hz : z∈box) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ Triple-B.comp (shotJacobian z)) z := by
    have d := (residual_hasStrictFDerivAt θ (time_positive hz) (by norm_num : (0:ℝ)<1/100)
      (actual_tube_of_chain broad_trajectory z hz)).hasFDerivAt
    exact (hasFDerivAt_id z).sub (B.hasFDerivAt.comp z d)
  have bound (z : Triple) (hz : z∈box) :
      ‖ContinuousLinearMap.id ℝ Triple-B.comp (shotJacobian z)‖≤(1/4:ℝ) :=
    checked_contraction (nearby_box_outer z hz (z 2) ⟨(time_positive hz).le,le_rfl⟩) (sixfold_box_entries hz)
  have contraction : ‖T x-T y‖≤(1/4:ℝ)*‖x-y‖ :=
    (convex_closedBall center radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (diff z hz).hasFDerivWithinAt) bound hy hx
  have image : ‖residual θ y‖≤|θ-φ| := by
    have a : rotatingV (seed y) (y 2)=0 := congrFun ry 0
    have b : rotatingQ (seed y) (y 2)=0 := congrFun ry 1
    have c : rotatingAngle (seed y) (y 2)=φ := sub_eq_zero.mp (congrFun ry 2)
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i;fin_cases i
    · change |rotatingV (seed y) (y 2)|≤_;rw [a,abs_zero];exact abs_nonneg _
    · change |rotatingQ (seed y) (y 2)|≤_;rw [b,abs_zero];exact abs_nonneg _
    · change |rotatingAngle (seed y) (y 2)-θ|≤_;rw [c,abs_sub_comm]
  have shift := (B.le_opNorm (residual θ y)).trans (mul_le_mul preconditioner_norm image
    (norm_nonneg _) (by norm_num))
  have v : ‖T x-y‖≤‖T x-T y‖+‖T y-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have tx : T x=x := by simp [T,rx]
  have ty : ‖T y-y‖=‖B (residual θ y)‖ := by simp [T]
  rw [tx,ty] at v
  rw [tx] at contraction
  linarith

abbrev SeamInterval := {θ : ℝ // |θ-Real.pi/6|≤seamRadius}
def seamBranch (θ : SeamInterval) : Triple :=
  Classical.choose (exists_nearby_axis_root θ.1 θ.2)
theorem seamBranch_spec (θ : SeamInterval) :
    seamBranch θ∈box ∧ residual θ.1 (seamBranch θ)=0 ∧
      ∀w∈box,residual θ.1 w=0 → w=seamBranch θ :=
  Classical.choose_spec (exists_nearby_axis_root θ.1 θ.2)

theorem seamBranch_lipschitz : LipschitzWith (28/3) seamBranch := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖seamBranch x-seamBranch y‖≤(28/3:ℝ)*dist (x:ℝ) (y:ℝ)
  simpa [Real.dist_eq] using seam_roots_distance
    (seamBranch_spec x).1 (seamBranch_spec y).1 (seamBranch_spec x).2.1 (seamBranch_spec y).2.1

theorem seamBranch_injective : Function.Injective seamBranch := by
  intro x y e
  have h := (seamBranch_spec x).2.1
  rw [e] at h
  have a : rotatingAngle (seed (seamBranch y)) (seamBranch y 2)-x.1=0 := congrFun h 2
  have b : rotatingAngle (seed (seamBranch y)) (seamBranch y 2)-y.1=0 := congrFun (seamBranch_spec y).2.1 2
  exact Subtype.ext (by linarith)

theorem many_reduced_offsets (N M : ℕ) :
    ∃p≥M,Nat.Prime p ∧ ∀j∈Icc 1 N,p.Coprime (6*p+j) ∧
      |seamAngle p (6*p+j)-Real.pi/6|≤seamRadius := by
  obtain ⟨p,hp,prime⟩:=Nat.exists_infinite_primes (M+1000000*N+2)
  refine ⟨p,by omega,prime,?_⟩
  intro j hj
  have h1 := hj.1;have h2 := hj.2
  refine ⟨?_,positive_offset_window _ _ prime.pos (by omega)⟩
  rw [Nat.coprime_mul_right_add_right,prime.coprime_iff_not_dvd]
  intro h
  have b:=Nat.le_of_dvd (by omega : 0<j) h
  omega

#print axioms seamBranch_lipschitz
#print axioms seamBranch_injective
#print axioms many_reduced_offsets
end ClosedSimilarity.AxisReturn.Sixfold.Tape
