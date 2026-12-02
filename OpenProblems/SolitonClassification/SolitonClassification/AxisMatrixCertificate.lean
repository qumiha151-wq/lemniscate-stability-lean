import SolitonClassification.SixfoldShootingBox

/-! A uniform three-by-three contraction certificate for closing an actual axis shot. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.MatrixCertificate
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open Sixfold (matrixOp basis)
open scoped NNReal

theorem eval_basis (A : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    matrixOp A (basis j) i=A i j := by
  fin_cases j <;> simp [matrixOp,basis]

theorem norm_le_three (L : Triple →L[ℝ] Triple) {e : ℝ} (he : 0≤e)
    (h : ∀i j, |L (basis j) i|≤e) : ‖L‖≤3*e := by
  have col (j : Fin 3) : ‖L (basis j)‖≤e := (pi_norm_le_iff_of_nonneg he).mpr (fun i=>h i j)
  apply L.opNorm_le_bound (by positivity)
  intro x
  have repl : x=x 0 • basis 0+x 1 • basis 1+x 2 • basis 2 := by
    ext k;fin_cases k <;> simp [basis]
  have each (j : Fin 3) : ‖x j • L (basis j)‖≤e*‖x‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul (col j) (norm_le_pi_norm x j) (norm_nonneg _) he
  calc ‖L x‖=‖x 0 • L (basis 0)+x 1 • L (basis 1)+x 2 • L (basis 2)‖ := by
         conv_lhs => rw [repl,map_add,map_add,map_smul,map_smul,map_smul]
       _ ≤ (‖x 0 • L (basis 0)‖+‖x 1 • L (basis 1)‖)+‖x 2 • L (basis 2)‖ :=
         (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
       _ ≤ _ := by linarith [each 0,each 1,each 2]

theorem root (n : ℤ) (center : Triple) (rad eps defect entryErr bmax : ℝ)
    (P R : Fin 3 → Fin 3 → ℝ)
    (hr : 0≤rad) (he : 0≤eps) (hd : 0≤defect) (hE : 0≤entryErr) (hb : 0≤bmax)
    (pbound : ∀i j, |P i j|≤bmax)
    (inverse : ∀i j, |(ContinuousLinearMap.id ℝ Triple-(matrixOp P).comp (matrixOp R)) (basis j) i|≤defect)
    (quality : 3*defect+(3*bmax)*(3*entryErr)≤1/2) (shift : (3*bmax)*eps≤rad/2)
    (time : ∀u∈closedBall center rad,0<u 2)
    (tube : ∀u∈closedBall center rad,∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) (1/100))
    (res : ∀i,|residual ((n:ℝ)*Real.pi) center i|≤eps)
    (jac : ∀u∈closedBall center rad,∀i j,|endpointColumn u (basis j) i-R i j|≤entryErr) :
    ∃u∈closedBall center rad,residual ((n:ℝ)*Real.pi) u=0 ∧
      (∀w∈closedBall center rad,residual ((n:ℝ)*Real.pi) w=0 → w=u) ∧
      IsClosedRotatingProfile (seed u) (2*u 2) ∧
      (∫s in 0..(2*u 2),rotatingK (seed u) s)=(n:ℝ)*(2*Real.pi) ∧
      ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution (2*u 2) X Y ∧
        (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧
        (∀t,(∫s in 0..(2*u 2),curveSpeed (X t) (Y t) s)=dilationScale t*(2*u 2)) := by
  let B := matrixOp P
  let J := matrixOp R
  have bn : ‖B‖≤3*bmax := norm_le_three _ hb (by simpa only [B,eval_basis] using pbound)
  have dn : ‖ContinuousLinearMap.id ℝ Triple-B.comp J‖≤3*defect := norm_le_three _ hd inverse
  have inj := preconditioner_injective_of_defect B J (dn.trans_lt (by nlinarith [mul_nonneg hb hE]))
  have sr : ‖residual ((n:ℝ)*Real.pi) center‖≤eps := (pi_norm_le_iff_of_nonneg he).mpr res
  have se := (B.le_opNorm (residual ((n:ℝ)*Real.pi) center)).trans
    (mul_le_mul bn sr (norm_nonneg _) (by positivity))
  have outer (u : Triple) (hu : u∈closedBall center rad) (s : ℝ) (hs : s∈Icc 0 (u 2)) :
      rotatingTrajectory (seed u) s∈outerTube := by
    apply outerTube_of_margin (tube u hu s hs);simp
  have bound (u : Triple) (hu : u∈closedBall center rad) :
      ‖ContinuousLinearMap.id ℝ Triple-B.comp (shotJacobian u)‖≤1/2 := by
    have ht := outer u hu (u 2) ⟨(time u hu).le,le_rfl⟩
    have m : ‖J-shotJacobian u‖≤3*entryErr := by
      apply norm_le_three _ hE
      intro i j
      change |matrixOp R (basis j) i-shotJacobian u (basis j) i|≤entryErr
      rw [eval_basis,jacobian_eq_endpointColumn u (basis j) ht,abs_sub_comm]
      exact jac u hu i j
    have eq : ContinuousLinearMap.id ℝ Triple-B.comp (shotJacobian u)=
        (ContinuousLinearMap.id ℝ Triple-B.comp J)+B.comp (J-shotJacobian u) := by
      apply ContinuousLinearMap.ext;intro v
      simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_sub];abel
    rw [eq]
    exact (norm_add_le _ _).trans ((add_le_add dn ((B.opNorm_comp_le _).trans
      (mul_le_mul bn m (norm_nonneg _) (by positivity)))).trans quality)
  have h := closed_evolution_of_box ((n:ℝ)*Real.pi) 1 n (by decide) (by push_cast;ring)
    center rad ((3*bmax)*eps) (1/2) B shotJacobian hr (by norm_num) inj
    (fun u hu => (residual_hasStrictFDerivAt _ (time u hu) (by norm_num : (0:ℝ)<1/100) (tube u hu)).hasFDerivAt)
    (fun u hu => by simpa using bound u hu) se (by norm_num;linarith) time outer
  simpa using h

#print axioms root
end ClosedSimilarity.AxisReturn.MatrixCertificate

