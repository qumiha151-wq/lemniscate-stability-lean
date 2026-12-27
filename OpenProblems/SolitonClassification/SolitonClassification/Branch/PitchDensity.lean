import SolitonClassification.Branch.BranchImage

/-! # Countable dense pitches and two-sided accumulation on the actual branch -/

noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SolitonClassification.Rotating.Branch

section
open CandidateRootBudget CandidatePitchBranch

variable {c : ℝ → Parameters} {t s x y L : ℝ} {p : Parameters} {u : ℚ}

def rational (t : ℝ) (u : ℚ) := angle t=2*π*(u:ℝ)
def realized (c : ℝ → Parameters) := {x : ℝ | ∃ t∈shifts, c t 4=x ∧ ∃ u, rational t u}
def narrow (c : ℝ → Parameters) := target ∩ realized c
def closes (p : Parameters) (L : ℝ) := IsClosedRotatingProfile (state p) L
def noncircular (p : Parameters) := ¬∃ k : ℝ, ∀ s, rotatingK (state p) s=k

theorem Member.signs (h : Member t p) : 2<p 0 ∧ 0<p 4 ∧ 0<p 2 :=
  CandidateInputs.parameter_signs_of_ball (r:=radius) le_rfl h.inside

theorem Member.ends (h : Member t p) :
    rotatingTrajectory (state p) (p 2)=rotatingTrajectory (state p) (-p 2)+angleVector (angle t) :=
  shifted_endpoint_match _ _ _ h.hit

theorem Member.global (h : Member t p) : ∀s,rotatingTrajectory (state p) s∈outerTube :=
  rotatingTrajectory_global_tube h.signs.2.2 h.ends h.tube

theorem Member.curved (h : Member t p) : noncircular p :=
  rotatingK_nonconstant_of_initial_bound h.signs.2.2 h.ends h.tube
    (by simpa [state,shootingInitial_apply] using h.signs.1)

theorem Member.closed (h : Member t p) (r : rational t u) :
    closes p ((u.den:ℝ)*(2*p 2)) := by
  apply closed_rotating_profile_of_endpoint h.signs.2.2 h.ends h.tube u.den u.den_pos u.num
  rw [show angle t=2*π*(u:ℝ) from r,Rat.cast_def]
  have d : (u.den:ℝ)≠0 := by exact_mod_cast u.den_nz
  field_simp

theorem countable (c : ℝ → Parameters) : (realized c).Countable := by
  apply (countable_range fun u : ℚ => c (2*π*u+112*π/57) 4).mono
  rintro x ⟨t,_,rfl,u,h⟩
  unfold rational angle at h
  exact ⟨u,congrArg (fun y => c y 4) (by linarith only [h])⟩

theorem Chart.actual (h : Chart c) (i : x∈realized c) :
    0<x ∧ ∃ t∈shifts,∃ u : ℚ,rational t u ∧ x=c t 4 ∧ noncircular (c t) ∧
      closes (c t) ((u.den:ℝ)*(2*c t 2)) := by
  obtain ⟨t,j,rfl,u,q⟩ := i
  have w := h.member t j
  exact ⟨w.signs.2.1,t,j,u,q,rfl,w.curved,w.closed q⟩

theorem Chart.dense (h : Chart c) (i : c span 4≤x) (j : x<y) (k : y≤c (-span) 4) :
    ∃ w∈realized c,x<w ∧ w<y := by
  obtain ⟨t,r,g,l,u,q⟩ := PitchContinuation.rational_holonomy_pitch_dense
    (θ:=-112*π/57) (neg_le_self span_pos.le) ((continuous_apply 4).comp_continuousOn h.cont)
    h.anti i j k
  exact ⟨_,⟨t,r,rfl,u,q⟩,g,l⟩

theorem Chart.narrow_dense (h : Chart c) :
    (narrow c).Countable ∧ ∀ x y,mid-halfWidth≤x → x<y → y≤mid+halfWidth →
      ∃ w∈narrow c,x<w ∧ w<y := by
  refine ⟨(countable c).mono inter_subset_right,?_⟩
  intro x y i j k
  obtain ⟨w,d,l,r⟩ := h.dense (h.left.le.trans i) j (k.trans h.right.le)
  exact ⟨w,⟨⟨i.trans_lt l,r.trans_le k⟩,d⟩,l,r⟩

end

/-! ## The certified root is approached from both sides -/

section
open CandidateRootBudget CandidatePitchBranch

variable {c : ℝ → Parameters} {t s x y L : ℝ} {p : Parameters} {u : ℚ}

theorem Chart.root (h : Chart c) :
    c 0 4∈realized c ∧ actualShootingMap CandidateInputs.phaseReal (c 0)=0 ∧
    ∀ p X Y,CandidateFinalAssembly.GeometricConclusion p X Y → c 0=p := by
  have r := h.member 0 zeroin
  have k : actualShootingMap CandidateInputs.phaseReal (c 0)=0 := by
    rw [r.hit,zero_smul]
  have j : rational 0 (-56/57) := by unfold rational angle;push_cast;ring
  exact ⟨⟨0,zeroin,rfl,-56/57,j⟩,k,fun _ _ _ v => v.unique_in_ball _ r.inside k⟩

theorem Chart.two_sided (h : Chart c) (δ : ℝ) (v : 0<δ) :
    (∃ x∈realized c,c 0 4-δ<x ∧ x<c 0 4) ∧ (∃ y∈realized c,c 0 4<y ∧ y<c 0 4+δ) := by
  have l := h.anti zeroin (right_mem_Icc.mpr (neg_le_self span_pos.le)) span_pos
  have r := h.anti (left_mem_Icc.mpr (neg_le_self span_pos.le)) zeroin (neg_neg_of_pos span_pos)
  obtain ⟨x,q,i,j⟩ := h.dense (le_max_left _ _) (max_lt l (sub_lt_self _ v)) r.le
  obtain ⟨y,w,k,b⟩ := h.dense l.le (lt_min r (lt_add_of_pos_right _ v)) (min_le_left _ _)
  exact ⟨⟨x,q,(max_lt_iff.mp i).2,j⟩,y,w,k,(lt_min_iff.mp b).2⟩

end

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.Chart.narrow_dense
#print axioms SolitonClassification.Rotating.Branch.Chart.actual
#print axioms SolitonClassification.Rotating.Branch.Chart.root
#print axioms SolitonClassification.Rotating.Branch.Chart.two_sided
