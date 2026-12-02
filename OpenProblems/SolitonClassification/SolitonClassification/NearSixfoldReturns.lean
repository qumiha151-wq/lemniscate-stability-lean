import SolitonClassification.SixfoldClosedExpander

/-! An explicit interval of real seam angles with locally unique actual
shooting roots, and closed physical flows for every rational seam in it. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

def seamRadius : ℝ := radius/32

theorem residual_at_nearby_center {θ : ℝ} (hθ : |θ-Real.pi/6|≤seamRadius) :
    ‖residual θ center‖ ≤ radius/16+seamRadius := by
  have c := center_residual_of_chain center_trajectory
  have pos : 0 ≤ seamRadius := by norm_num [seamRadius,radius]
  apply (pi_norm_le_iff_of_nonneg (by norm_num [seamRadius,radius])).mpr
  intro i
  fin_cases i
  · change |rotatingV (seed center) (center 2)|≤_
    exact (c 0).trans (by linarith)
  · change |rotatingQ (seed center) (center 2)|≤_
    exact (c 1).trans (by linarith)
  · change |rotatingAngle (seed center) (center 2)-θ|≤_
    have e : |rotatingAngle (seed center) (center 2)-Real.pi/6|≤radius/16 := c 2
    have f := abs_sub_le (rotatingAngle (seed center) (center 2)) (Real.pi/6) θ
    rw [abs_sub_comm (Real.pi/6) θ] at f
    linarith

theorem nearby_box_outer (u : Triple) (hu : u∈box) (s : ℝ) (hs : s∈Icc 0 (u 2)) :
    rotatingTrajectory (seed u) s∈outerTube := by
  apply outerTube_of_margin (actual_tube_of_chain broad_trajectory u hu s hs)
  simp

theorem exists_nearby_axis_root (θ : ℝ) (hθ : |θ-Real.pi/6|≤seamRadius) :
    ∃u∈box, residual θ u=0 ∧ ∀w∈box,residual θ w=0 → w=u := by
  have bound := (B.le_opNorm (residual θ center)).trans
    (mul_le_mul preconditioner_norm (residual_at_nearby_center hθ) (norm_nonneg _) (by norm_num))
  apply exists_unique_zero_of_preconditioned_bounds (residual θ) shotJacobian B center radius
    (7*(radius/16+seamRadius)) (1/4) (by norm_num [radius]) (by norm_num)
    (preconditioner_injective_of_defect B J (preconditioner_defect.trans_lt (by norm_num)))
  · intro u hu
    exact (residual_hasStrictFDerivAt θ (time_positive hu) (by norm_num : (0:ℝ)<1/100)
      (actual_tube_of_chain broad_trajectory u hu)).hasFDerivAt
  · intro u hu
    exact checked_contraction (nearby_box_outer u hu (u 2) ⟨(time_positive hu).le,le_rfl⟩)
      (sixfold_box_entries hu)
  · exact bound
  · norm_num [radius,seamRadius]

def physicalReturn (u : Triple) (m : ℕ) (n : ℤ) : Prop :=
  IsClosedRotatingProfile (seed u) ((m:ℝ)*(2*u 2)) ∧
  (∫s in 0..((m:ℝ)*(2*u 2)),rotatingK (seed u) s)=(n:ℝ)*(2*Real.pi) ∧
  ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution ((m:ℝ)*(2*u 2)) X Y ∧
    (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧
    (∀t,(∫s in 0..((m:ℝ)*(2*u 2)),curveSpeed (X t) (Y t) s)=dilationScale t*((m:ℝ)*(2*u 2)))

theorem actual_rational_seam {θ : ℝ} {m : ℕ} {n : ℤ} (hm : 0<m)
    (hθ : |θ-Real.pi/6|≤seamRadius) (seam : (m:ℝ)*(2*θ)=(n:ℝ)*(2*Real.pi)) :
    ∃u∈box,residual θ u=0 ∧ (∀w∈box,residual θ w=0 → w=u) ∧ physicalReturn u m n := by
  obtain ⟨u,hu,root,unique⟩:=exists_nearby_axis_root θ hθ
  have ev : 8*rotatingTrajectory (seed u) (u 2) 1=0 := congrFun root 0
  have eq : rotatingTrajectory (seed u) (u 2) 3=0 := congrFun root 1
  have ea : rotatingTrajectory (seed u) (u 2) 5-θ=0 := congrFun root 2
  refine ⟨u,hu,root,unique,axis_return_evolution (time_positive hu) hm (nearby_box_outer u hu)
    ((mul_eq_zero.mp ev).resolve_left (by norm_num)) eq ?_⟩
  change (m:ℝ)*(2*rotatingTrajectory (seed u) (u 2) 5)=(n:ℝ)*(2*Real.pi)
  rwa [sub_eq_zero.mp ea]

def seamAngle (p q : ℕ) : ℝ := Real.pi*(p:ℝ)/(q:ℝ)

theorem seam_window {p q : ℕ} (hq : 0<q)
    (strip : |6*(p:ℝ)-(q:ℝ)| * Real.pi ≤ (6*(q:ℝ))*seamRadius) :
    |seamAngle p q-Real.pi/6|≤seamRadius := by
  have h : (0:ℝ)<q := by exact_mod_cast hq
  rw [show seamAngle p q-Real.pi/6=(6*(p:ℝ)-(q:ℝ))*Real.pi/(6*(q:ℝ)) by
        unfold seamAngle;field_simp,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : (0:ℝ)<6*q)]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem rational_seam_flow {p q : ℕ} (hq : 0<q) (hw : |seamAngle p q-Real.pi/6|≤seamRadius) :
    ∃u∈box,residual (seamAngle p q) u=0 ∧ (∀w∈box,residual (seamAngle p q) w=0 → w=u) ∧
      physicalReturn u q (p:ℤ) := by
  apply actual_rational_seam hq hw
  simp only [seamAngle,Int.cast_natCast]
  field_simp

theorem unit_offset_window {p q : ℕ} (hq : 5000000≤q) (hd : |6*(p:ℝ)-(q:ℝ)|≤1) :
    |seamAngle p q-Real.pi/6|≤seamRadius := by
  apply seam_window (by omega)
  have hx : (5000000:ℝ)≤q := by exact_mod_cast hq
  have hb := mul_le_mul_of_nonneg_right hd Real.pi_pos.le
  simp only [one_mul] at hb
  norm_num [seamRadius,radius]
  linarith only [hb,hx,Real.pi_lt_d20]

theorem positive_offset_window (p j : ℕ) (hp : 0<p) (hj : 1000000*j≤p) :
    |seamAngle p (6*p+j)-Real.pi/6|≤seamRadius := by
  apply seam_window (by omega)
  push_cast
  rw [show 6*(p:ℝ)-(6*(p:ℝ)+j)= -(j:ℝ) by ring,abs_neg,abs_of_nonneg (by positivity : (0:ℝ)≤j)]
  have bound : 1000000*(j:ℝ)≤p := by exact_mod_cast hj
  have piBound := mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity : (0:ℝ)≤j)
  norm_num [seamRadius,radius]
  linarith

theorem both_offsets (p : ℕ) (hp : 1000000≤p) :
    ∀q∈({6*p-1,6*p+1}:Set ℕ),
      ∃u∈box,residual (seamAngle p q) u=0 ∧
        (∀w∈box,residual (seamAngle p q) w=0 → w=u) ∧ physicalReturn u q (p:ℤ) := by
  intro q hq
  rcases hq with rfl|hq
  · apply rational_seam_flow (by omega)
    apply unit_offset_window (by omega)
    rw [Nat.cast_sub (by omega : 1≤6*p)]
    push_cast
    norm_num
  · have eq : q=6*p+1 := hq
    subst q
    apply rational_seam_flow (by omega)
    apply positive_offset_window p 1 (by omega) (by omega)

#print axioms exists_nearby_axis_root
#print axioms rational_seam_flow
#print axioms unit_offset_window
#print axioms positive_offset_window
#print axioms both_offsets
end ClosedSimilarity.AxisReturn.Sixfold.Tape
