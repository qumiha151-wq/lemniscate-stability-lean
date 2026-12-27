import SolitonClassification.Branch.BranchCost

/-! # The image closure for irrational angular holonomy on the continued branch -/

noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SolitonClassification.Rotating.Branch

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

open Complex (I)

def turn (x : ℝ) := Complex.exp (x*I)
def curve (a : State) (s : ℝ) : ℂ := (rotatingX a s:ℂ)+rotatingY a s*I

theorem turn_add (x y) : turn (x+y)=turn x*turn y := by
  rw [turn,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem turn_zero : turn 0=1 := by simp [turn]

theorem support (a : State) (s) :
    curve a s=((rotatingQ a s:ℂ)+rotatingP a s*I)*turn (rotatingAngle a s) := by
  unfold curve rotatingX rotatingY ClosedSimilarity.profileX ClosedSimilarity.profileY turn
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  push_cast
  linear_combination -((rotatingP a s:ℂ)*Complex.sin (rotatingAngle a s))*Complex.I_sq

theorem radius_sq (a : State) (s) :
    ‖curve a s‖^2=rotatingP a s^2+rotatingQ a s^2 := by
  rw [support,turn,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    Complex.I_im,Complex.add_im,Complex.mul_im]
  ring

theorem Member.rotation (h : Member t p) (s : ℝ) :
    curve (state p) (s+2*p 2)=curve (state p) s*turn (angle t) := by
  have e : rotatingAngle (state p) (s+2*p 2)=rotatingAngle (state p) s+angle t :=
    rotatingTrajectory_angle_shift h.ends s
  have r : Function.Periodic (rotatingP (state p)) (2*p 2) :=
    rotatingTrajectory_coordinate_periodic h.ends 2 (by decide)
  have q : Function.Periodic (rotatingQ (state p)) (2*p 2) :=
    rotatingTrajectory_coordinate_periodic h.ends 3 (by decide)
  rw [support,support,r s,q s,e,turn_add,mul_assoc]

end

/-! ## Density of the rotations of every point at irrational holonomy -/

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

open Complex (I)

def symmetries (a : State) : AddSubgroup ℝ where
  carrier := {d | ∃ P : ℝ,∀ s,curve a (s+P)=curve a s*turn d}
  zero_mem' := ⟨0,fun s => by rw [add_zero,turn_zero,mul_one]⟩
  add_mem' := by
    rintro x y ⟨p,k⟩ ⟨q,r⟩
    exact ⟨p+q,fun s => by rw [←add_assoc,r,k,turn_add,mul_assoc]⟩
  neg_mem' := by
    rintro x ⟨p,k⟩
    refine ⟨-p,fun s => ?_⟩
    have u := k (s+ -p)
    rw [add_assoc,neg_add_cancel,add_zero] at u
    calc
      _ = curve a (s+ -p)*(turn x*turn (-x)) := by
        rw [←turn_add,add_neg_cancel,turn_zero,mul_one]
      _ = _ := by rw [←mul_assoc,←u]

theorem Member.dense_turns (h : Member t p) (v : ¬∃ u : ℚ,rational t u) :
    Dense (symmetries (state p):Set ℝ) := by
  have b : angle t∈symmetries (state p) := ⟨2*p 2,h.rotation⟩
  have e : 2*π∈symmetries (state p) := by
    have f : turn (2*π)=1 := by
      unfold turn
      push_cast
      exact Complex.exp_two_pi_mul_I
    exact ⟨0,fun s => by rw [add_zero,f,mul_one]⟩
  rcases (symmetries (state p)).dense_or_cyclic with w|⟨x,w⟩
  · exact w
  rw [w,AddSubgroup.mem_closure_singleton] at e b
  obtain ⟨m,i⟩ := b
  obtain ⟨n,j⟩ := e
  rw [zsmul_eq_mul] at i j
  have l : (n:ℝ)≠0 := left_ne_zero_of_mul (j.trans_ne (by positivity : 2*π≠0))
  apply (v ⟨Rat.divInt m n,?_⟩).elim
  unfold rational
  rw [Rat.cast_divInt,←i,←j]
  field_simp

theorem circle (d : Dense (symmetries a:Set ℝ)) (s : ℝ) (z : ℂ)
    (j : ‖curve a s‖=‖z‖) : z∈closure (range (curve a)) := by
  have k : Continuous (fun u : ℝ => curve a s*turn u) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).const_mul _
  have sub : (fun u => curve a s*turn u) '' (symmetries a:Set ℝ)⊆range (curve a) := by
    rintro _ ⟨u,⟨P,b⟩,rfl⟩
    exact ⟨s+P,b s⟩
  have c := closure_mono sub (mem_closure_image k.continuousAt (d (z.arg-(curve a s).arg)))
  have f : curve a s*turn (z.arg-(curve a s).arg)=z := by
    calc
      _ = ‖curve a s‖*turn (curve a s).arg*turn (z.arg-(curve a s).arg) := by
        unfold turn
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_assoc,←turn_add,add_sub_cancel,j,turn,Complex.norm_mul_exp_arg_mul_I]
  exact f ▸ c

end

/-! ## Closure of the image and separation of the two limiting radii -/

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

open Complex (I)

theorem Member.not_constant (h : Member t p)
    (j : ∀s,‖curve (state p) s‖=r) : False := by
  let a := state p
  have v : ∀s,rotatingTrajectory a s∈outerTube := h.global
  have b (s) : rotatingQ a s=0 := by
    have d := ((rotatingP_derivative v s).pow 2).add ((rotatingQ_derivative v s).pow 2)
    have k : HasDerivAt (fun x => (rotatingP a ^ 2) x + (rotatingQ a ^ 2) x) 0 s := by
      apply (hasDerivAt_const s (r^2)).congr_of_eventuallyEq
      filter_upwards with x
      exact (radius_sq a x).symm.trans (congrArg (fun z : ℝ => z^2) (j x))
    have f := d.unique k
    norm_num at f
    linarith only [f]
  have u (s) : HasDerivAt (rotatingP a) 0 s := by
    simpa only [b,mul_zero] using rotatingP_derivative v s
  have g (s) : rotatingP a s=rotatingP a 0 :=
    is_const_of_deriv_eq_zero (fun z => (u z).differentiableAt) (fun z => (u z).deriv) s 0
  have m (s) : 1+rotatingK a s*rotatingP a 0=0 := by
    rw [←g s]
    apply (rotatingQ_derivative v s).unique
    exact (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall b)
  have nz : rotatingP a 0≠0 := fun e => by simpa [e] using m 0
  refine h.curved ⟨rotatingK a 0,fun s => mul_right_cancel₀ nz ?_⟩
  change rotatingK a s * _ = _
  linarith only [m s,m 0]

theorem Member.annulus (h : Member t p) (v : ¬∃ u : ℚ,rational t u) :
    ∃ r R : ℝ,0≤r ∧ r<R ∧ closure (range (curve (state p)))={z | ‖z‖∈Icc r R} := by
  let a := state p
  let L := 2*p 2
  have k : 0<L := mul_pos (by norm_num) h.signs.2.2
  let f : ℝ → ℝ := fun s => ‖curve a s‖
  have c : Continuous f := by
    obtain ⟨_,_,_,_,_,x,y⟩ := rotating_position_smooth h.global
    exact ((Complex.continuous_ofReal.comp x.continuous).add
      ((Complex.continuous_ofReal.comp y.continuous).mul continuous_const)).norm
  have u : Function.Periodic f L := by
    intro s
    unfold f L a
    rw [h.rotation,norm_mul,turn,Complex.norm_exp_ofReal_mul_I,mul_one]
  have e := nonempty_Icc.mpr k.le
  obtain ⟨x,i,lo⟩ := isCompact_Icc.exists_isMinOn e c.continuousOn
  obtain ⟨y,j,hi⟩ := isCompact_Icc.exists_isMaxOn e c.continuousOn
  have b (s) : f s∈Icc (f x) (f y) := by
    obtain ⟨z,o,l⟩ := u.exists_mem_Ico k s 0
    rw [zero_add] at o
    rw [l]
    exact ⟨lo (Ico_subset_Icc_self o),hi (Ico_subset_Icc_self o)⟩
  have r : f x<f y := by
    by_contra! w
    exact h.not_constant (r:=f x) (fun s => ((b s).2.trans w).antisymm (b s).1)
  refine ⟨_,_,norm_nonneg (curve a x),r,Set.Subset.antisymm ?_ ?_⟩
  · apply closure_minimal _ (isClosed_Icc.preimage continuous_norm)
    rintro _ ⟨s,rfl⟩
    exact b s
  intro z l
  obtain ⟨s,_,o⟩ := (c.continuousOn.surjOn_Icc i j) (show ‖z‖∈Icc (f x) (f y) from l)
  exact circle (h.dense_turns v) s z o

end

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.support
#print axioms SolitonClassification.Rotating.Branch.radius_sq
#print axioms SolitonClassification.Rotating.Branch.Member.rotation
#print axioms SolitonClassification.Rotating.Branch.Member.dense_turns
#print axioms SolitonClassification.Rotating.Branch.circle
#print axioms SolitonClassification.Rotating.Branch.Member.not_constant
#print axioms SolitonClassification.Rotating.Branch.Member.annulus
