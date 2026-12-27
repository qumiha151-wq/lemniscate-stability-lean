import SolitonClassification.Branch.PitchDensity

/-! # Geometric periods and the denominator of a turning angle -/

noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SolitonClassification.Rotating.Branch

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

theorem periodic_deriv {f : ℝ → ℝ} (h : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  have e : (fun t => f (t+L))=f := funext h
  rw [←deriv_comp_add_const, e]

def closesAt (a : State) (L : ℝ) :=
  Function.Periodic (rotatingX a) L ∧ Function.Periodic (rotatingY a) L

structure Returns (a : State) (L : ℝ) : Prop where
  k : Function.Periodic (rotatingK a) L
  v : Function.Periodic (rotatingV a) L
  p : Function.Periodic (rotatingP a) L
  q : Function.Periodic (rotatingQ a) L
  angle : ∃ m : ℤ,rotatingAngle a L-rotatingAngle a 0=m*(2*π)

theorem returns (g : ∀ s,rotatingTrajectory a s∈outerTube)
    (h : closesAt a L) : Returns a L := by
  have X := periodic_deriv h.1
  have Y := periodic_deriv h.2
  have k : Function.Periodic (rotatingK a) L := by
    intro t
    rw [←rotating_position_curvature g,←rotating_position_curvature g,X t,Y t,
        periodic_deriv Y t,periodic_deriv X t]
  have dv : deriv (rotatingK a)=rotatingV a := funext fun s => (rotatingK_derivative g s).deriv
  have u (s) : cos (rotatingAngle a (s+L))=cos (rotatingAngle a s) := by
    rw [←(rotating_position_derivatives g _).1.deriv,←(rotating_position_derivatives g s).1.deriv,X s]
  have v (s) : sin (rotatingAngle a (s+L))=sin (rotatingAngle a s) := by
    rw [←(rotating_position_derivatives g _).2.deriv,←(rotating_position_derivatives g s).2.deriv,Y s]
  have b (s) : rotatingP a s=rotatingY a s*cos (rotatingAngle a s)-
      rotatingX a s*sin (rotatingAngle a s) := by
    unfold rotatingY rotatingX ClosedSimilarity.profileY ClosedSimilarity.profileX
    linear_combination -rotatingP a s * Real.sin_sq_add_cos_sq (rotatingAngle a s)
  have j (s) : rotatingQ a s=rotatingX a s*cos (rotatingAngle a s)+
      rotatingY a s*sin (rotatingAngle a s) := by
    unfold rotatingY rotatingX ClosedSimilarity.profileY ClosedSimilarity.profileX
    linear_combination -rotatingQ a s * Real.sin_sq_add_cos_sq (rotatingAngle a s)
  refine ⟨k,dv ▸ periodic_deriv k,?_,?_,?_⟩
  · intro s
    rw [b (s+L),h.2 s,u s,h.1 s,v s,←b]
  · intro s
    rw [j (s+L),h.1 s,u s,h.2 s,v s,←j]
  have eq : cos (rotatingAngle a L-rotatingAngle a 0)=1 := by
    have o := u 0
    have w := v 0
    rw [zero_add] at o w
    rw [Real.cos_sub,o,w,←sq,←sq,Real.cos_sq_add_sin_sq]
  obtain ⟨m,l⟩ := (Real.cos_eq_one_iff _).mp eq
  exact ⟨m,l.symm⟩

end

/-! ## A short interval of strict decrease for the curvature derivative -/

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

theorem high_start (v : valid p) : 7<rotatingK (state p) 0 := by
  have z : (7:ℚ)<Candidate.parameters 0-candidateWideTimeRadius := by decide +kernel
  have z₁ := (Rat.cast_lt (K:=ℝ)).mpr z
  push_cast at z₁
  have d : ‖p-candidateParameterCenter‖≤radius := by
    rwa [←dist_eq_norm,←mem_closedBall]
  have k := (norm_le_pi_norm _ 0).trans d
  rw [Real.norm_eq_abs,Pi.sub_apply] at k
  simp only [rotatingK,rotatingTrajectory_zero,state,shootingInitial_apply,Matrix.cons_val_zero]
  unfold radius candidateParameterCenter at k
  linarith only [(abs_le.mp k).1,z₁]

theorem no_short_period (g : ∀s,rotatingTrajectory a s∈outerTube)
    (v : 7<rotatingK a 0) (j : 0<L) (w : Function.Periodic (rotatingK a) L) :
    1/40<L := by
  by_contra! e
  have d : ∀t,HasDerivAt (rotatingK a) (rotatingV a t) t := rotatingK_derivative g
  have m (t) (l : t∈Icc 0 L) : 6<rotatingK a t := by
    have b (s : ℝ) (_ : s∈Icc 0 L) : ‖rotatingV a s‖≤36 := by
      rw [Real.norm_eq_abs,rotatingV,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
      linarith only [(g s).2.1]
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (d s).hasDerivWithinAt) b (convex_Icc (0:ℝ) L) (left_mem_Icc.mpr j.le) l
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg l.1] at h
    linarith only [v,e,l.2,(abs_le.mp h).1]
  have neg (t) (l : t∈Icc 0 L) : deriv (rotatingV a) t<0 := by
    rw [(rotatingV_derivative g t).deriv]
    have r : (6:ℝ)^3 < rotatingK a t^3 := pow_lt_pow_left₀ (m t l) (by norm_num) (by decide)
    have h : |rotatingP a t|≤17/2 := (g t).2.2.1
    have k : |a 4*rotatingQ a t|≤(1/50)*(17/2) := by
      rw [abs_mul,←rotatingTrajectory_parameter_constant a t]
      exact mul_le_mul (g t).2.2.2.2 (g t).2.2.2.1 (abs_nonneg _) (by norm_num)
    linarith only [(abs_le.mp h).1,(abs_le.mp k).1,r]
  have eq : deriv (rotatingK a)=rotatingV a := funext fun x => (d x).deriv
  have u := periodic_deriv w 0
  rw [eq,zero_add] at u
  have c : Differentiable ℝ (rotatingV a) := fun x => (rotatingV_derivative g x).differentiableAt
  exact (strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) L) c.continuous.continuousOn
    (fun t i => neg t (interior_subset i)) (left_mem_Icc.mpr j.le) (right_mem_Icc.mpr j.le) j).ne u

end

/-! ## Commensurability without assuming a primitive shooting block -/

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

def periods (a : State) : AddSubgroup ℝ where
  carrier := {z | Function.Periodic (rotatingK a) z}
  add_mem' := fun h k => Function.Periodic.add_period h k
  zero_mem' := fun x => by rw [add_zero]
  neg_mem' := fun h => Function.Periodic.neg h

theorem blocks (g : ∀s,rotatingTrajectory a s∈outerTube)
    (v : 7<rotatingK a 0) (j : 0<L) (w : Function.Periodic (rotatingK a) L)
    (k : 0<T) (o : Function.Periodic (rotatingK a) T) :
    ∃ n d : ℕ,0<d ∧ (d:ℝ)/40<L ∧ (d:ℝ)*T=(n:ℝ)*L := by
  let H := periods a
  have neq : H≠⊥ := AddSubgroup.ne_bot_iff_exists_ne_zero.mpr ⟨⟨L,w⟩,fun e =>
    j.ne' (congrArg Subtype.val e)⟩
  have f : Disjoint (H:Set ℝ) (Ioo 0 (1/40)) := by
    rw [Set.disjoint_left]
    intro z u i
    exact (no_short_period g v i.1 u).not_ge i.2.le
  obtain ⟨b,h⟩ := AddSubgroup.exists_isLeast_pos neq (by norm_num : (0:ℝ)<1/40) f
  have z := no_short_period g v h.1.2 h.1.1
  have pick (x) (u : x∈H) (p : 0<x) : ∃ d : ℕ,0<d ∧ (d:ℝ)*b=x := by
    rw [AddSubgroup.cyclic_of_min h, AddSubgroup.mem_closure_singleton] at u
    obtain ⟨i,y⟩ := u
    rw [zsmul_eq_mul] at y
    have o : 0<(i:ℝ) := pos_of_mul_pos_left (y.trans_gt p) h.1.2.le
    have m : 0 < i := by exact_mod_cast o
    refine ⟨i.toNat,by omega,?_⟩
    rw [←Int.cast_natCast,Int.toNat_of_nonneg m.le,y]
  obtain ⟨d,r,y⟩ := pick L w j
  obtain ⟨n,_,x⟩ := pick T o k
  refine ⟨n,d,r,?_,?_⟩
  · rw [←y,div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left z (by positivity)
  rw [←x,←y]
  ring

theorem lift_angle (g : ∀s,rotatingTrajectory a s∈outerTube) (h : Returns a L) :
    ∃ m : ℤ,∀ s,rotatingAngle a (s+L)=rotatingAngle a s+(m:ℝ)*(2*π) := by
  obtain ⟨m,u⟩ := h.angle
  let d s := rotatingAngle a (s+L)-rotatingAngle a s
  have z (s) : HasDerivAt d 0 s := by
    have e := ((rotatingAngle_derivative g (s+L)).comp_add_const s L).sub
      (rotatingAngle_derivative g s)
    rwa [h.k s,sub_self] at e
  refine ⟨m,fun s => sub_eq_iff_eq_add'.mp ?_⟩
  have v := is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
    (fun s => (z s).deriv) s 0
  simpa only [d,zero_add,u] using v

end

/-! ## Necessary rational angle and the denominator bound for every closing length -/

section
open CandidateRootBudget CandidatePitchBranch

variable {a : State} {r L s x y t T d : ℝ} {p : Parameters} {u : ℚ} {c : ℝ → Parameters}

theorem Member.necessary (h : Member t p) (z : 0<L) (q : closesAt (state p) L) :
    ∃ u : ℚ,rational t u ∧ (u.den:ℝ)/40<L := by
  have v := returns h.global q
  obtain ⟨n,d,j,r,e⟩ := blocks h.global (high_start h.inside) z v.k
    (show 0<2*p 2 from mul_pos (by norm_num) h.signs.2.2)
    (rotatingTrajectory_coordinate_periodic h.ends 0 (by decide))
  obtain ⟨m,k⟩ := lift_angle h.global v
  have u := additive_holonomy_nat_mul k n 0
  have x := additive_holonomy_nat_mul (theta:=rotatingAngle (state p))
    (L:=2*p 2) (d:=angle t) (rotatingTrajectory_angle_shift h.ends) d 0
  rw [e,u] at x
  have b := add_left_cancel x
  have a := Nat.le_of_dvd j (Int.natCast_dvd_natCast.mp (Rat.den_dvd (n*m) d))
  refine ⟨Rat.divInt (n*m) d,?_,lt_of_le_of_lt (div_le_div_of_nonneg_right
    (by exact_mod_cast a) (by norm_num)) r⟩
  unfold rational
  rw [Rat.cast_divInt,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  have o : (d:ℝ)≠0 := by positivity
  field_simp
  linarith only [b]

theorem Member.closes_iff (h : Member t p) :
    (∃ L,0<L ∧ closesAt (state p) L) ↔ ∃ u : ℚ,rational t u := by
  constructor
  · rintro ⟨L,l,q⟩
    obtain ⟨u,i,_⟩ := h.necessary l q
    exact ⟨u,i⟩
  rintro ⟨u,i⟩
  have k := h.closed i
  exact ⟨_,k.1,k.2.2.2.1,k.2.2.2.2.1⟩

end

end SolitonClassification.Rotating.Branch

#print axioms SolitonClassification.Rotating.Branch.periodic_deriv
#print axioms SolitonClassification.Rotating.Branch.returns
#print axioms SolitonClassification.Rotating.Branch.no_short_period
#print axioms SolitonClassification.Rotating.Branch.high_start
#print axioms SolitonClassification.Rotating.Branch.blocks
#print axioms SolitonClassification.Rotating.Branch.lift_angle
#print axioms SolitonClassification.Rotating.Branch.Member.necessary
#print axioms SolitonClassification.Rotating.Branch.Member.closes_iff
