import SolitonClassification.AxisPhysicalVariations

/-! A concrete shooting box for an elastic expander with seam angle π/6. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

def center : Triple := ![2.721011746495837,2.3996269478895877,2.5176639590121384]
def radius : ℝ := 1/2^18
def box := Metric.closedBall center radius
def basis (j : Fin 3) : Triple := Pi.single j 1
def matrixOp (M : Fin 3 → Fin 3 → ℝ) : Triple →L[ℝ] Triple :=
  ContinuousLinearMap.pi fun i => (M i 0) • ContinuousLinearMap.proj 0 +
    (M i 1) • ContinuousLinearMap.proj 1 + (M i 2) • ContinuousLinearMap.proj 2
def reference : Fin 3 → Fin 3 → ℝ :=
  ![![0.358,7.862,6.140],![-0.718,3.738,2.533],![0.023,-3.242,-2.217]]
def B : Triple →L[ℝ] Triple := matrixOp
  ![![-0.043,-1.473,-1.802],![-0.911,-0.556,-3.158],![1.332,0.798,4.149]]
def J : Triple →L[ℝ] Triple := matrixOp reference

private theorem on_basis (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    matrixOp M (basis j) i=M i j := by
  fin_cases j <;> simp [matrixOp,basis]

private theorem column_norm (L : Triple →L[ℝ] Triple) (r : Triple)
    (h : ∀j,‖L (basis j)‖≤r j) : ‖L‖≤r 0+r 1+r 2 := by
  have rr (j : Fin 3) : 0≤r j := (norm_nonneg _).trans (h j)
  apply L.opNorm_le_bound (by linarith [rr 0,rr 1,rr 2])
  intro w
  have repr : w=w 0 • basis 0+w 1 • basis 1+w 2 • basis 2 := by
    ext i;fin_cases i <;> simp [basis]
  have term (i : Fin 3) : ‖w i • L (basis i)‖≤r i*‖w‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul (h i) (norm_le_pi_norm w i) (norm_nonneg _) (rr i)
  calc ‖L w‖ = ‖w 0 • L (basis 0)+w 1 • L (basis 1)+w 2 • L (basis 2)‖ := by
               conv_lhs => rw [repr,map_add,map_add,map_smul,map_smul,map_smul]
       _ ≤ (‖w 0 • L (basis 0)‖+‖w 1 • L (basis 1)‖)+‖w 2 • L (basis 2)‖ :=
         (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
       _ ≤ _ := by linarith [term 0,term 1,term 2]

theorem preconditioner_norm : ‖B‖≤7 := by
  let r : Triple := ![1.34,1.48,4.15]
  have h (j : Fin 3) : ‖B (basis j)‖≤r j := by
    apply (pi_norm_le_iff_of_nonneg (by fin_cases j <;> norm_num [r])).mpr
    intro i
    simp only [B,on_basis,Real.norm_eq_abs]
    fin_cases i <;> fin_cases j <;> norm_num [r]
  exact (column_norm B r h).trans (by change (1.34:ℝ)+1.48+4.15≤7;norm_num)

theorem preconditioner_defect : ‖ContinuousLinearMap.id ℝ Triple-B.comp J‖≤3/100 := by
  let D := ContinuousLinearMap.id ℝ Triple-B.comp J
  have h (j : Fin 3) : ‖D (basis j)‖≤1/100 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i;fin_cases i <;> fin_cases j <;>
      norm_num (config := { decide := true }) [D,B,J,reference,matrixOp,basis,Pi.single_apply,Real.norm_eq_abs,
        Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  exact (column_norm D (fun _ => 1/100) h).trans (by norm_num)

def EntryBounds (u : Triple) : Prop :=
  ∀i j : Fin 3,|endpointColumn u (basis j) i-reference i j|≤1/100

theorem checked_contraction {u : Triple} (ht : rotatingTrajectory (seed u) (u 2)∈outerTube) (h : EntryBounds u) :
    ‖ContinuousLinearMap.id ℝ Triple-B.comp (shotJacobian u)‖≤1/4 := by
  have hcol (j : Fin 3) : ‖(J-shotJacobian u) (basis j)‖≤1/100 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    change |matrixOp reference (basis j) i-shotJacobian u (basis j) i|≤_
    rw [on_basis,abs_sub_comm,jacobian_eq_endpointColumn u (basis j) ht];exact h i j
  have hj : ‖J-shotJacobian u‖≤3/100 :=
    (column_norm _ (fun _ => 1/100) hcol).trans (by norm_num)
  have eq : ContinuousLinearMap.id ℝ Triple-B.comp (shotJacobian u)=
      (ContinuousLinearMap.id ℝ Triple-B.comp J)+B.comp (J-shotJacobian u) := by
    apply ContinuousLinearMap.ext;intro v
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_sub];abel
  rw [eq]
  apply (norm_add_le _ _).trans
  have b := (B.opNorm_comp_le (J-shotJacobian u)).trans
    (mul_le_mul preconditioner_norm hj (norm_nonneg _) (by norm_num))
  linarith [preconditioner_defect]

theorem time_positive {u : Triple} (hu : u∈box) : 0<u 2 := by
  have h : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have e := (norm_le_pi_norm (u-center) 2).trans h
  change |u 2-center 2|≤radius at e
  have b := (abs_le.mp e).1
  rw [show center 2=2.5176639590121384 by rfl] at b
  norm_num [radius] at b
  linarith

/-- The remaining hypotheses are pointwise numerical bounds on this one fixed box. -/
theorem sixfold_evolution_of_enclosures
    (tube : ∀u∈box,∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) (1/100))
    (endpoint : ∀i : Fin 3,|residual (Real.pi/6) center i|≤radius/16)
    (entries : ∀u∈box,EntryBounds u) :
    ∃u∈box,residual (Real.pi/6) u=0 ∧ (∀w∈box,residual (Real.pi/6) w=0 → w=u) ∧
      IsClosedRotatingProfile (seed u) (12*u 2) ∧ (∫s in 0..(12*u 2),rotatingK (seed u) s)=2*Real.pi ∧
      ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution (12*u 2) X Y ∧
        (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧
        (∀t,(∫s in 0..(12*u 2),curveSpeed (X t) (Y t) s)=dilationScale t*(12*u 2)) := by
  have hr : 0≤radius := by norm_num [radius]
  have shot : ‖residual (Real.pi/6) center‖≤radius/16 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr endpoint
  have bound := (B.le_opNorm (residual (Real.pi/6) center)).trans
    (mul_le_mul preconditioner_norm shot (norm_nonneg _) (by norm_num))
  have inj := preconditioner_injective_of_defect B J (preconditioner_defect.trans_lt (by norm_num))
  have res := closed_evolution_of_box (Real.pi/6) 6 1 (by decide) (by push_cast;ring)
    center radius (7*(radius/16)) (1/4) B shotJacobian hr (by norm_num) inj
    (fun u hu => (residual_hasStrictFDerivAt _ (time_positive hu) (by norm_num : (0:ℝ)<1/100) (tube u hu)).hasFDerivAt)
    (fun u hu => by
      have ht : rotatingTrajectory (seed u) (u 2)∈outerTube := by
        apply outerTube_of_margin (tube u hu (u 2) ⟨(time_positive hu).le,le_rfl⟩);simp
      simpa using checked_contraction ht (entries u hu)) bound (by norm_num [radius])
    (fun _ hu => time_positive hu) (fun u hu t ht => by
      apply outerTube_of_margin (tube u hu t ht);simp)
  simpa only [box,Nat.cast_ofNat,Int.cast_one,one_mul,show ∀x : ℝ,6*(2*x)=12*x by intro x;ring] using res

#print axioms sixfold_evolution_of_enclosures
end ClosedSimilarity.AxisReturn.Sixfold
