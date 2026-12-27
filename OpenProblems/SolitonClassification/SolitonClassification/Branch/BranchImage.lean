import SolitonClassification.CandidatePitchBranch

/-! # Certified shooting branch and coverage of the specified pitch interval -/

noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SolitonClassification.Rotating.Branch

section
open CandidateRootBudget CandidatePitchBranch

def span : ℝ := 1/10^26
def shifts := Icc (-span) span
def mid : ℝ := candidateParameterCenter 4
def halfWidth : ℝ := 5/10^34
def target := Ioo (mid-halfWidth) (mid+halfWidth)
def angle (t : ℝ) := -112*π/57+t
def state (c : Parameters) := shootingInitial CandidateInputs.phaseReal c
def valid (c : Parameters) := c∈closedBall candidateParameterCenter radius
def capError : ℝ := 1/10^30+82*(1/10^27)
theorem span_pos : 0<span := by unfold span; positivity
theorem zeroin : (0:ℝ)∈shifts := ⟨neg_nonpos.mpr span_pos.le,span_pos.le⟩
theorem half_pos : 0<halfWidth := by unfold halfWidth; positivity

structure Member (t : ℝ) (c : Parameters) : Prop where
  inside : valid c
  hit : actualShootingMap CandidateInputs.phaseReal c=t • angleDirection
  tube : ∀s∈Icc (-c 2) (c 2),rotatingTrajectory (state c) s∈outerTube

structure Chart (c : ℝ → Parameters) : Prop where
  member : ∀ t∈shifts,Member t (c t)
  cont : ContinuousOn c shifts
  anti : StrictAntiOn (fun t => c t 4) shifts
  left : c span 4<mid-halfWidth
  right : mid+halfWidth<c (-span) 4

theorem direction_bound : ‖CandidatePreconditioner.B angleDirection‖ ≤ 82 := by
  have p : ‖angleDirection‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    fin_cases i <;> norm_num [angleDirection]
  have h := mul_le_mul CandidatePreconditioner.actual_preconditioner_norm p
    (norm_nonneg _) (by norm_num)
  exact (CandidatePreconditioner.B.le_opNorm angleDirection).trans (by simpa using h)

theorem column : CandidatePreconditioner.B angleDirection 4 < -10.5 := by
  have hc : CandidatePreconditioner.rawB 4 4 < -(21:ℚ)/2 := by decide +kernel
  have hr := (Rat.cast_lt (K:=ℝ)).mpr hc
  push_cast at hr
  have e : (CandidatePreconditioner.rawB 4 4:ℝ) < -10.5 := by linarith only [hr]
  simpa [CandidatePreconditioner.B,parameterMatrixOperator_apply,angleDirection,
    Fin.sum_univ_succ] using e

end

/-! ## The certified image covers the printed interval -/

section
open CandidateRootBudget CandidatePitchBranch

theorem endpoints (F : Parameters → Parameters) (D : Parameters → Parameters →L[ℝ] Parameters)
    (hF : ∀ z, valid z → HasFDerivAt F (D z) z)
    (hD : ∀ z, valid z →
      ‖ContinuousLinearMap.id ℝ Parameters - CandidatePreconditioner.B.comp (D z)‖ ≤ (contraction:ℝ))
    (hc : ‖CandidatePreconditioner.B (F candidateParameterCenter)‖ ≤ capError)
    {c : ℝ → Parameters} (e : ∀ t∈shifts,valid (c t) ∧ F (c t) = t • angleDirection) :
    c span 4<mid-halfWidth ∧ mid+halfWidth<c (-span) 4 := by
  let B := CandidatePreconditioner.B
  let p := candidateParameterCenter
  let T : Parameters → Parameters := fun z => z-B (F z)
  have v : valid p := mem_closedBall_self radius_pos.le
  have dT (z) (hz : z∈closedBall p radius) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ Parameters - B.comp (D z)) z :=
    (hasFDerivAt_id z).sub (B.hasFDerivAt.comp z (hF z hz))
  have k (t) (j : t∈shifts) :
      |c t 4-mid-t*B angleDirection 4|≤(contraction:ℝ)*radius+capError := by
    obtain ⟨w,r⟩ := e t j
    have g := (convex_closedBall p radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (dT z hz).hasFDerivWithinAt) hD v w
    have u : ‖c t-p‖≤radius := by rwa [←dist_eq_norm,←mem_closedBall]
    have a : c t-p-t • B angleDirection=T (c t)-T p-B (F p) := by
      unfold T
      rw [r,map_smul]
      abel
    have z := (norm_sub_le (T (c t)-T p) (B (F p))).trans (add_le_add
      (g.trans (mul_le_mul_of_nonneg_left u contraction.coe_nonneg)) hc)
    rw [←a] at z
    exact (norm_le_pi_norm (c t-p-t • B angleDirection) 4).trans z
  have a := (abs_le.mp (k span (right_mem_Icc.mpr (neg_le_self span_pos.le)))).2
  have b := (abs_le.mp (k (-span) (left_mem_Icc.mpr (neg_le_self span_pos.le)))).1
  have h : B angleDirection 4 < -10.5 := column
  norm_num [span,contraction,radius,candidateWideTimeRadius,capError,halfWidth] at a b ⊢
  constructor <;> linarith only [a,b,h]

end

/-! ## Shooting on the entire branch from the two signed grids -/

section
open CandidateRootBudget CandidatePitchBranch

theorem chart_of_enclosures
    (plus : ActualFlowMatrixBounds 1 (by norm_num) horizon Candidate.initial tubeRadius initialSet 8000 16000)
    (minus : ActualFlowMatrixBounds (-1) (by norm_num) horizon Candidate.initial tubeRadius initialSet 8000 16000)
    (y : Parameters)
    (hvalue : ‖y-actualShootingMap CandidateInputs.phaseReal candidateParameterCenter‖≤(1:ℝ)/10^27)
    (hjacobian : ‖CandidatePreconditioner.J-
      actualShootingDerivative CandidateInputs.phaseReal candidateParameterCenter‖≤(1:ℝ)/10^5)
    (hresidual : ‖CandidatePreconditioner.B y‖≤(1:ℝ)/10^30) :
    ∃ c, Chart c := by
  let e := CandidateInputs.phaseReal
  let F := actualShootingMap e
  let D := actualShootingDerivative e
  let B := CandidatePreconditioner.B
  let p := candidateParameterCenter
  have hR : 0<tubeRadius := by have h:=radius_pos; dsimp [tubeRadius]; positivity
  have hsub : initialSet ⊆ ball Candidate.initial tubeRadius := by
    intro a ha
    have h := mem_ball.mp (initial_set_inside_quarter_tube ha)
    exact mem_ball.mpr (by linarith)
  let P := plus.toTrueCertificate hsub
  let M := minus.toTrueCertificate hsub
  have hdF (z) (hz : z∈closedBall p radius) : HasFDerivAt F (D z) z := by
    obtain ⟨ht,hs⟩ := parameter_domain hz
    exact (actualShootingMap_hasStrictFDerivAt e horizon hR plus.tube minus.tube
      ht (initial_set_inside_quarter_tube hs)).hasFDerivAt
  have hD (z) (hz : z∈closedBall p radius) :
      ‖ContinuousLinearMap.id ℝ Parameters - B.comp (D z)‖ ≤ (contraction:ℝ) := by
    have var := actualShootingDerivative_sharp_variation e CandidateInputs.phase_bounds.1
      CandidateInputs.phase_bounds.2 horizon_bounds.1.le hR (by norm_num) (by norm_num)
      plus.tube minus.tube (convex_closedBall Candidate.initial radius) initial_set_inside_quarter_tube
      P.derivativeBound M.derivativeBound P.inverse M.inverse P.inverseContinuous M.inverseContinuous
      P.inverseIdentity M.inverseIdentity P.inverseBound M.inverseBound
      (parameter_domain hz) (parameter_domain (mem_closedBall_self radius_pos.le))
    exact (preconditioned_derivative_from_center D B CandidatePreconditioner.J (by norm_num)
      (by have h := horizon_bounds.1; dsimp [trueJointVariationBudget]; positivity)
      CandidatePreconditioner.actual_preconditioner_norm
      hjacobian var (mem_closedBall.mp hz) CandidatePreconditioner.actual_preconditioner_defect).trans
      contraction_budget
  let η : ℝ := (1:ℝ)/10^30+82*(1/10^27)
  have center : ‖B (F p)‖ ≤ η := by
    have differ := B.le_opNorm (y-F p)
    rw [map_sub, norm_sub_rev] at differ
    have h := mul_le_mul CandidatePreconditioner.actual_preconditioner_norm hvalue
      (norm_nonneg _) (by norm_num)
    have tri := norm_sub_le_norm_sub_add_norm_sub (B (F p)) (B y) 0
    simp only [sub_zero] at tri
    dsimp only [η]; linarith
  have hτ : 0<span := span_pos
  have self : η+span*‖B angleDirection‖+(contraction:ℝ)*radius≤radius := by
    have b := mul_le_mul_of_nonneg_left direction_bound hτ.le
    calc
      _ ≤ η+span*82+(contraction:ℝ)*radius := by linarith
      _ ≤ _ := by norm_num [η,span,radius,contraction,candidateWideTimeRadius]
  have neg : B angleDirection 4+(contraction:ℝ)*‖B angleDirection‖/(1-(contraction:ℝ))<0 := by
    have b := direction_bound
    have bb := column
    dsimp only [B,contraction]
    norm_num
    linarith only [b,bb]
  obtain ⟨c,hc,u,anti,_⟩ := PitchContinuation.dense_pitch_of_certificate
    (θ := -112*Real.pi/57) (4:Fin 5) F D B p angleDirection contraction radius_pos.le
    hτ (by norm_num [contraction]) CandidatePreconditioner.actual_preconditioner_injective
    hdF hD center self neg
  obtain ⟨a,b⟩ := endpoints F D hdF hD center hc
  refine ⟨c,?_,u,anti,a,b⟩
  intro t j
  obtain ⟨w,r⟩ := hc t j
  exact ⟨w,r,CandidateFinalAssembly.two_sided_tube_of_parameter_ball plus.tube minus.tube w⟩

end

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.column
#print axioms SolitonClassification.Rotating.Branch.direction_bound
#print axioms SolitonClassification.Rotating.Branch.endpoints
#print axioms SolitonClassification.Rotating.Branch.chart_of_enclosures
