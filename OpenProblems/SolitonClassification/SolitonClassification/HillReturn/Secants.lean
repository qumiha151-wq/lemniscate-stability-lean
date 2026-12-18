import SolitonClassification.HillReturn.Waves

/-! # Nonlinear equations in phase and uniform two-point bounds -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {w : E × F} {x : ℝ}

theorem _root_.HasDerivAt.hfst (h : HasDerivAt f w x) :
    HasDerivAt (fun t => (f t).1) w.1 x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt x h

theorem _root_.HasDerivAt.hsnd (h : HasDerivAt f w x) :
    HasDerivAt (fun t => (f t).2) w.2 x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt x h

end

/-- Amplitude minus one, support error, tangential error, oriented pitch. -/
abbrev State := ℝ × ℝ × ℝ × ℝ

namespace Phase
variable {P : ℝ} (Q : Profile P)

/-- Oriented seam matching and reversal at a curvature extremum of the oscillator. -/
def flip (y : State) : State := (y.1,-y.2.1,y.2.2.1,-y.2.2.2)
def rev (y : State) : State := (y.1,y.2.1,-y.2.2.1,-y.2.2.2)
def mirror (y : State) : State := (y.1,-y.2.1,-y.2.2.1,y.2.2.2)

@[simp] theorem flip_flip (y) : flip (flip y) = y := by simp [flip]
@[simp] theorem rev_rev (y) : rev (rev y) = y := by simp [rev]
@[simp] theorem mirror_mirror (y) : mirror (mirror y) = y := by simp [mirror]
@[simp] theorem flip_rev (y) : flip (rev y) = mirror y := by simp [flip,rev,mirror]
@[simp] theorem mirror_flip (y) : mirror (flip y) = rev y := by simp [mirror,flip,rev]
@[simp] theorem mirror_norm (y) : ‖mirror y‖ = ‖y‖ := by simp [mirror,Prod.norm_def]

/-- The phase is chosen from the pair (curvature, curvature derivative).
The nonzero amplitude is (2v²+u⁴)^(1/4). -/
def amp (y : State) := 1 + y.1
def quart (l : ℝ) := (l+1)*(l^2+1)/2
def tan (x : ℝ) (y : State) := y.2.2.1 + (amp y)^3 * Q.q x * Q.p x
def push (x : ℝ) (y : State) := 5/4 * y.2.1 + y.2.2.2 * tan Q x y
def speed (x : ℝ) (y : State) := amp y + Q.q x * push Q x y / (amp y)^2

/-- The four exact equations in oscillator phase. -/
def rhs (x : ℝ) (y : State) : State :=
  (-Q.p x * push Q x y / (amp y * speed Q x y),
   -3 * amp y * Q.q x * y.2.2.1 / speed Q x y,
   (-quart (amp y) * y.1 + amp y * Q.q x * (3/2*y.2.1 + push Q x y)) / speed Q x y,
   0)

def turn (x : ℝ) (y : State) :=
  -Q.q x^2 * push Q x y / (amp y^2 * speed Q x y)

def thrust (x : ℝ) (y : State) := 5/4 * y.2.1 + y.2.2.2 * Q.q x * Q.p x

/-- Linearization in these four coordinates. -/
def lin (x : ℝ) (y : State) : State :=
  (-Q.p x * thrust Q x y,
   -3 * Q.q x * y.2.2.1,
   -2*y.1 + Q.q x * (3/2*y.2.1 + thrust Q x y),
   0)

def twist (x : ℝ) (y : State) := -Q.q x^2 * thrust Q x y

def regular (x : ℝ) (y : State) : Prop := 0 < amp y ∧ 0 < speed Q x y

@[simp] theorem amp_zero : amp 0 = 1 := by simp [amp]
@[simp] theorem tan_zero (x) : tan Q x 0 = Q.q x * Q.p x := by simp [tan]
@[simp] theorem push_zero (x) : push Q x 0 = 0 := by simp [push]
@[simp] theorem speed_zero (x) : speed Q x 0 = 1 := by simp [speed]
@[simp] theorem rhs_zero (x) : rhs Q x 0 = 0 := by simp [rhs]
@[simp] theorem turn_zero (x) : turn Q x 0 = 0 := by simp [turn]
theorem regular_zero (x) : regular Q x 0 := by simp [regular]

theorem turn_identity {x y} (hr : regular Q x y) :
    amp y * Q.q x / speed Q x y = Q.q x + turn Q x y := by
  have a := hr.1.ne'
  have b := hr.2.ne'
  unfold turn
  field_simp
  unfold speed
  field_simp
  ring

theorem mirror_tan (x y) : tan Q (P-x) (mirror y) = -tan Q x y := by
  simp only [tan,mirror,amp,Q.reflection,Q.p_reflect]
  ring

theorem mirror_push (x y) : push Q (P-x) (mirror y) = -push Q x y := by
  rw [push,mirror_tan]
  simp only [push,mirror]
  ring

theorem mirror_speed (x y) : speed Q (P-x) (mirror y) = speed Q x y := by
  rw [speed,mirror_push,Q.reflection,neg_mul_neg]
  rfl

theorem mirror_rhs (x y) : rhs Q (P-x) (mirror y) = -mirror (rhs Q x y) := by
  unfold rhs
  rw [mirror_push,mirror_speed,Q.reflection,Q.p_reflect]
  ext <;> simp [amp,mirror] <;> ring

theorem mirror_turn (x y) : turn Q (P-x) (mirror y) = -turn Q x y := by
  unfold turn
  rw [Q.reflection,mirror_push,mirror_speed,neg_sq]
  simp only [amp,mirror]
  ring

def short (r : ℝ) (f : ℝ → State) : Prop :=
  ∀ x ∈ Icc 0 P, ‖f x‖ < r ∧ HasDerivAt f (rhs Q x (f x)) x

variable {Q} {r : ℝ} {f g : ℝ → State}

theorem short.cont (h : short Q r f) : ContinuousOn f (Icc 0 P) :=
  fun x hx => (h x hx).2.continuousAt.continuousWithinAt

theorem short.mono (h : short Q r f) {s : ℝ} (hr : r ≤ s) : short Q s f :=
  fun x hx => ⟨(h x hx).1.trans_le hr,(h x hx).2⟩

def back (P : ℝ) (f : ℝ → State) (x : ℝ) := mirror (f (P-x))

theorem short.backwards (h : short Q r f) : short Q r (back P f) := by
  intro x hx
  obtain ⟨n,d⟩ := h (P-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  refine ⟨by simpa [back] using n,?_⟩
  have t := d.hfst.prodMk (d.hsnd.hfst.neg.prodMk (d.hsnd.hsnd.hfst.neg.prodMk d.hsnd.hsnd.hsnd))
  have e := t.scomp x ((hasDerivAt_id' x).const_sub P)
  change HasDerivAt (back P f) (rhs Q x (mirror (f (P-x)))) x
  have j := mirror_rhs Q (P-x) (f (P-x))
  rw [sub_sub_cancel] at j
  rw [j]
  apply e.congr_deriv
  simp [mirror]

theorem short.pitch (h : short Q r f) {x : ℝ} (hx : x ∈ Icc 0 P) :
    (f x).2.2.2 = (f 0).2.2.2 := by
  have d (t : ℝ) (ht : t ∈ uIcc (0:ℝ) x) :
      HasDerivAt (fun s => (f s).2.2.2) 0 t := by
    rw [uIcc_of_le hx.1] at ht
    exact (h t ⟨ht.1,ht.2.trans hx.2⟩).2.hsnd.hsnd.hsnd
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt d (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at v
  exact sub_eq_zero.mp v.symm

end Phase

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

/-- A remainder with vanishing strict derivative at the base orbit. The two
samples may approach each other faster than they approach the orbit. -/
def Flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → State → E) : Prop :=
  ∀ x : ℝ, HasStrictFDerivAt (Function.uncurry f) (0 : (ℝ × State) →L[ℝ] E) (x,0)

namespace Flat
variable {f g : ℝ → State → ℝ}

theorem add (a : Flat f) (b : Flat g) : Flat (fun x y => f x y + g x y) := by
  intro x
  have t := (a x).add (b x)
  rw [zero_add] at t
  exact t

theorem sub (a : Flat f) (b : Flat g) : Flat (fun x y => f x y - g x y) := by
  intro x
  have t := (a x).sub (b x)
  rw [sub_zero] at t
  exact t

theorem scale (a : Flat f) (z : ∀ x, f x 0 = 0) {c : ℝ → ℝ}
    (h : ContDiff ℝ 1 c) : Flat (fun x y => c x * f x y) := by
  intro x
  have h' : ContDiffAt ℝ 1 (fun v : ℝ × State => c v.1) (x,0) :=
    (h.comp contDiff_fst).contDiffAt
  have d := (h'.hasStrictFDerivAt (by simp)).mul (a x)
  simp only [Function.uncurry,z,smul_zero,zero_smul,zero_add] at d
  exact d

theorem product {c : ℝ → State → ℝ} {b : ℝ → ℝ}
    (hc : ∀ x, ContDiffAt ℝ 1 (Function.uncurry c) (x,0))
    (hb : ContDiff ℝ 1 b) (eq : ∀ x, c x 0 = b x)
    (hg : ∀ x, ContDiffAt ℝ 1 (Function.uncurry g) (x,0))
    (z : ∀ x, g x 0 = 0) :
    Flat (fun x y => (c x y - b x) * g x y) := by
  intro x
  have v : ContDiffAt ℝ 1 (fun p : ℝ × State => b p.1) (x,0) := (hb.comp contDiff_fst).contDiffAt
  have d := (((hc x).sub v).hasStrictFDerivAt (by simp)).mul
    ((hg x).hasStrictFDerivAt (by simp))
  simp only [Function.uncurry,eq,z,sub_self,zero_smul,zero_add] at d
  exact d

theorem transfer {c : ℝ → State → ℝ} {b : ℝ → ℝ}
    (hc : ∀ x, ContDiffAt ℝ 1 (Function.uncurry c) (x,0))
    (hb : ContDiff ℝ 1 b) (eq : ∀ x, c x 0 = b x)
    (hf : ∀ x, ContDiffAt ℝ 1 (Function.uncurry f) (x,0))
    (z : ∀ x, f x 0 = 0) (w : ∀ x, g x 0 = 0)
    (d : Flat (fun x y => f x y - g x y)) :
    Flat (fun x y => c x y * f x y - b x * g x y) := by
  convert (product hc hb eq hf z).add (d.scale (by simp [z,w]) hb) using 1
  ext x y
  ring

theorem zero : Flat (fun _ _ => (0:ℝ)) := fun _ => hasStrictFDerivAt_const _ _

/-- Compactness turns the local vanishing derivative into a uniform two-point bound. -/
theorem small {P : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → State → E} (h : Flat u) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ x ∈ Icc 0 P, ∀ y z : State, ‖y‖ < r → ‖z‖ < r →
      ‖u x y - u x z‖ ≤ ε * ‖y-z‖ := by
  let F : ℝ × (State × State) → ((ℝ × State) × (ℝ × State)) :=
    fun p => ((p.1,p.2.1),(p.1,p.2.2))
  let A : Set (ℝ × State × State) := {p |
    ‖u p.1 p.2.1 - u p.1 p.2.2‖ ≤ ε * ‖p.2.1-p.2.2‖}
  have v : Icc (0:ℝ) P ×ˢ ({0} : Set (State × State)) ⊆ interior A := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    subst y
    rw [mem_interior_iff_mem_nhds]
    have t : Tendsto F (𝓝 (x,0)) (𝓝 ((x,(0:State)),(x,(0:State)))) :=
      (show Continuous F by unfold F; fun_prop).continuousAt
    filter_upwards [t.eventually ((h x).isLittleO.def he)] with p hp
    simpa [A,F,Prod.norm_def] using hp
  obtain ⟨a,b,_,ob,sa,sb,d⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton isOpen_interior v
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (sb (mem_singleton (0:State × State))))
  refine ⟨r,hr,fun x hx y z hy hz => ?_⟩
  have k : (y,z) ∈ b := hb (by simpa [Metric.mem_ball,Prod.norm_def] using And.intro hy hz)
  change (x,y,z) ∈ A
  exact interior_subset (d (show (x,y,z) ∈ a ×ˢ b from ⟨sa hx,k⟩))

end Flat

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

theorem smooth_of_rate {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (c : Continuous g) :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (h x).differentiableAt,by
    rw [show deriv f = g from funext fun x => (h x).deriv]; exact c⟩

namespace Profile
variable {P : ℝ} (Q : Profile P)

@[fun_prop] theorem smooth_q : ContDiff ℝ 1 Q.q := smooth_of_rate Q.dq Q.cp
@[fun_prop] theorem smooth_p : ContDiff ℝ 1 Q.p := smooth_of_rate Q.dp (Q.cq.pow 3).neg
variable {Q} {F : Wave}
theorem Solves.smooth_f (s : Q.Solves F) : ContDiff ℝ 1 F.f := smooth_of_rate s.df s.slope_cont
theorem Solves.smooth_y (s : Q.Solves F) : ContDiff ℝ 1 F.y :=
  smooth_of_rate s.dy ((continuous_const.mul (Q.cq.pow 2)).mul s.cont)
end Profile

namespace Phase
variable {P : ℝ} (Q : Profile P)

theorem amp_smooth : ContDiff ℝ 1 amp := by unfold amp; fun_prop
theorem tan_smooth : ContDiff ℝ 1 (Function.uncurry (tan Q)) := by
  unfold Function.uncurry tan amp
  fun_prop

theorem push_smooth : ContDiff ℝ 1 (Function.uncurry (push Q)) := by
  unfold Function.uncurry push tan amp
  fun_prop

theorem speed_smooth (x : ℝ) (y : State) (h : 0 < amp y) :
    ContDiffAt ℝ 1 (Function.uncurry (speed Q)) (x,y) := by
  have a : (amp y)^2 ≠ 0 := by positivity
  have t := Q.smooth_q
  apply (amp_smooth.comp contDiff_snd).contDiffAt.add
  exact (((t.comp contDiff_fst).mul (push_smooth Q)).contDiffAt.div
    ((amp_smooth.comp contDiff_snd).pow 2).contDiffAt a)

theorem push_flat : Flat (fun x y => push Q x y - thrust Q x y) := by
  have e := Flat.product (c:=tan Q) (b:=fun x => Q.q x * Q.p x)
    (g:=fun _ y => y.2.2.2) (fun x => (tan_smooth Q).contDiffAt)
    (Q.smooth_q.mul Q.smooth_p) (tan_zero Q)
    (by intro x; unfold Function.uncurry; fun_prop) (by simp)
  convert e using 1
  ext x y
  unfold push thrust
  ring

theorem l_flat : Flat (fun x y => (rhs Q x y).1 - (lin Q x y).1) := by
  have t := Flat.transfer (c:=fun x y => -Q.p x / (amp y * speed Q x y)) (b:=fun x => -Q.p x)
    (by
      intro x
      exact (Q.smooth_p.neg.comp contDiff_fst).contDiffAt.div
        ((amp_smooth.comp contDiff_snd).contDiffAt.mul (speed_smooth Q x 0 (by simp)))
        (by simp))
    Q.smooth_p.neg (by simp) (fun x => (push_smooth Q).contDiffAt)
    (push_zero Q) (by simp [thrust]) (push_flat Q)
  convert t using 1
  ext x y
  simp only [rhs,lin]
  ring

theorem e_flat : Flat (fun x y => (rhs Q x y).2.1 - (lin Q x y).2.1) := by
  have t := Flat.product (c:=fun x y => -3 * amp y * Q.q x / speed Q x y)
    (b:=fun x => -3 * Q.q x) (g:=fun _ y => y.2.2.1)
    (by
      intro x
      apply ContDiffAt.div _ (speed_smooth Q x 0 (by simp)) (by simp [Function.uncurry])
      unfold amp
      fun_prop)
    (by fun_prop) (by simp) (by intro x; unfold Function.uncurry; fun_prop) (by simp)
  convert t using 1
  ext x y
  simp only [rhs,lin]
  ring

theorem d_flat : Flat (fun x y => (rhs Q x y).2.2.1 - (lin Q x y).2.2.1) := by
  have a := Flat.product (c:=fun x y => -quart (amp y) / speed Q x y)
    (b:=fun _ => -2) (g:=fun _ y => y.1)
    (by
      intro x
      apply ContDiffAt.div _ (speed_smooth Q x 0 (by simp)) (by simp [Function.uncurry])
      unfold amp quart
      fun_prop)
    contDiff_const (by norm_num [quart]) (by intro x; unfold Function.uncurry; fun_prop) (by simp)
  have e : Flat (fun x y => (3/2*y.2.1 + push Q x y) - (3/2*y.2.1 + thrust Q x y)) := by
    simpa only [add_sub_add_left_eq_sub] using
      (show Flat (fun x y => push Q x y - thrust Q x y) from push_flat Q)
  have b := Flat.transfer (c:=fun x y => amp y * Q.q x / speed Q x y)
    (b:=Q.q) (f:=fun x y => 3/2*y.2.1 + push Q x y)
    (by
      intro x
      exact ((amp_smooth.comp contDiff_snd).mul (Q.smooth_q.comp contDiff_fst)).contDiffAt.div
        (speed_smooth Q x 0 (by simp)) (by simp))
    Q.smooth_q (by simp)
    (by
      intro x
      apply ContDiffAt.add _ (push_smooth Q).contDiffAt
      fun_prop)
    (by simp) (by simp [thrust]) e
  convert a.add b using 1
  ext x y
  simp only [rhs,lin]
  ring

theorem turn_flat : Flat (fun x y => turn Q x y - twist Q x y) := by
  have t := Flat.transfer (c:=fun x y => -Q.q x^2 / (amp y^2 * speed Q x y))
    (b:=fun x => -Q.q x^2)
    (by
      intro x
      exact ((Q.smooth_q.pow 2).neg.comp contDiff_fst).contDiffAt.div
        (((amp_smooth.pow 2).comp contDiff_snd).contDiffAt.mul (speed_smooth Q x 0 (by simp)))
        (by simp))
    (Q.smooth_q.pow 2).neg (by simp) (fun x => (push_smooth Q).contDiffAt)
    (push_zero Q) (by simp [thrust]) (push_flat Q)
  convert t using 1
  ext x y
  unfold turn twist
  ring

theorem rhs_flat : Flat (fun x y => rhs Q x y - lin Q x y) := by
  intro x
  have v := (l_flat Q x).prodMk ((e_flat Q x).prodMk ((d_flat Q x).prodMk (Flat.zero x)))
  have a {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] :
      (0 : (ℝ × State) →L[ℝ] E).prod (0 : (ℝ × State) →L[ℝ] F) = 0 := by
    apply ContinuousLinearMap.ext; intro z; rfl
  rw [a,a,a] at v
  simpa only [Function.uncurry,rhs,lin,Prod.mk_sub_mk,sub_zero] using! v

end Phase

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

/-- The last coordinate accumulates the angle after subtraction of the
reference speed. It is passive and places no constraint on smallness. -/
abbrev Aug := State × ℝ

namespace Phase
variable {P : ℝ} (Q : Profile P)

def tangent (x : ℝ) (v : Aug) : Aug := (lin Q x v.1, twist Q x v.1)
def field (x : ℝ) (y : State) : Aug := (rhs Q x y, turn Q x y)

theorem field_flat : Flat (fun x y => field Q x y - tangent Q x (y,0)) := by
  intro x
  have v := (rhs_flat Q x).prodMk (turn_flat Q x)
  have k : (0 : (ℝ × State) →L[ℝ] State).prod (0 : (ℝ × State) →L[ℝ] ℝ) = 0 := by
    apply ContinuousLinearMap.ext; intro z; rfl
  rw [k] at v
  exact v

def matrix (x : ℝ) : Aug →L[ℝ] Aug where
  toFun := tangent Q x
  map_add' u v := by ext <;> simp [tangent,lin,twist,thrust] <;> ring
  map_smul' k v := by ext <;> simp [tangent,lin,twist,thrust] <;> ring
  cont := by
    unfold tangent lin twist thrust
    fun_prop

theorem matrix_cont : Continuous (matrix Q) := by
  rw [continuous_clm_apply]
  intro z
  change Continuous (fun x => tangent Q x z)
  have u := Q.cq
  have v := Q.cp
  unfold tangent lin twist thrust
  fun_prop

/-- The homogeneous augmented system, including the pitch as a constant. -/
def response (u : State) := LinearODE.solution (matrix Q) (u,0)

theorem response_zero (u) : response Q u 0 = (u,0) :=
  LinearODE.initial _ (matrix_cont Q)

theorem response_deriv (u x) : HasDerivAt (response Q u) (matrix Q x (response Q u x)) x :=
  LinearODE.evolves _ (matrix_cont Q) x

def transfer : State →L[ℝ] Aug :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun y => response Q y P
       map_add' := by
         intro u v
         have e : EqOn (response Q (u+v)) (response Q u + response Q v) (Icc 0 P) := by
           apply LinearODE.unique (matrix_cont Q) (fun x _ => response_deriv Q _ x)
           · intro x _
             simpa only [Pi.add_apply,map_add] using (response_deriv Q u x).add (response_deriv Q v x)
           · simp [response_zero]
         exact e (right_mem_Icc.mpr Q.pos.le)
       map_smul' := by
         intro a v
         have e : EqOn (response Q (a • v)) (a • response Q v) (Icc 0 P) := by
           apply LinearODE.unique (matrix_cont Q) (fun x _ => response_deriv Q _ x)
           · intro x _
             simpa only [Pi.smul_apply,map_smul] using (response_deriv Q v x).const_smul a
           · simp [response_zero]
         exact e (right_mem_Icc.mpr Q.pos.le)
    } : State →ₗ[ℝ] Aug)

theorem transfer_apply (u) : transfer Q u = response Q u P := rfl

def arc (r : ℝ) (f : ℝ → Aug) : Prop :=
  (f 0).2 = 0 ∧ ∀ x ∈ Icc 0 P, ‖(f x).1‖ < r ∧ HasDerivAt f (field Q x (f x).1) x

variable {Q} {r s : ℝ} {f g : ℝ → Aug}

theorem arc.smaller (h : arc Q r f) (a : r ≤ s) : arc Q s f :=
  ⟨h.1,fun x hx => ⟨(h.2 x hx).1.trans_le a,(h.2 x hx).2⟩⟩

theorem arc.state (h : arc Q r f) : short Q r (fun x => (f x).1) :=
  fun x hx => ⟨(h.2 x hx).1,(h.2 x hx).2.hfst⟩

theorem arc.cont (h : arc Q r f) : ContinuousOn f (Icc 0 P) :=
  fun x hx => (h.2 x hx).2.continuousAt.continuousWithinAt

theorem arc.pitch (h : arc Q r f) {x} (hx : x ∈ Icc 0 P) :
    (f x).1.2.2.2 = (f 0).1.2.2.2 := h.state.pitch hx

def reflect (P : ℝ) (f : ℝ → Aug) (x : ℝ) : Aug :=
  (mirror (f (P-x)).1, (f (P-x)).2 - (f P).2)

theorem arc.reflected (h : arc Q r f) : arc Q r (reflect P f) := by
  refine ⟨by simp [reflect],fun x hx => ?_⟩
  have d := h.state.backwards x hx
  have e := (h.2 (P-x) ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩).2.hsnd
  have t := (e.comp x ((hasDerivAt_id' x).const_sub P)).sub_const (f P).2
  have j := mirror_turn Q (P-x) (f (P-x)).1
  rw [sub_sub_cancel] at j
  have b : HasDerivAt (fun a => (f (P-a)).2 - (f P).2)
      (turn Q x (mirror (f (P-x)).1)) x := by
    apply t.congr_deriv
    simp [field,j]
  exact ⟨d.1,d.2.prodMk b⟩

theorem arc.initial (h : arc Q r f) (k : arc Q r g) :
    f 0 - g 0 = ((f 0).1 - (g 0).1,0) := by
  ext <;> simp [h.1,k.1]

theorem arc.initial_norm (h : arc Q r f) (k : arc Q r g) :
    ‖f 0 - g 0‖ = ‖(f 0).1 - (g 0).1‖ := by
  rw [h.initial k]
  simp [Prod.norm_def]

end Phase

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Phase
variable {P : ℝ} {Q : Profile P} {r : ℝ} {f g : ℝ → Aug}

def err (Q : Profile P) (x : ℝ) (y : State) := field Q x y - tangent Q x (y,0)

/-- A uniform bound on nonlinear secants, along the entire reference segment. -/
def quiet (Q : Profile P) (K δ r : ℝ) : Prop :=
  0 ≤ K ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
  (∀ x ∈ Icc 0 P, ‖matrix Q x‖ ≤ K) ∧
  ∀ x ∈ Icc 0 P, ∀ y z : State, ‖y‖ < r → ‖z‖ < r →
      ‖err Q x y - err Q x z‖ ≤ δ * ‖y-z‖

namespace quiet
variable {K δ : ℝ}

theorem secant (d : quiet Q K δ r) (h : arc Q r f) (k : arc Q r g) {x : ℝ}
    (hx : x ∈ Icc 0 P) :
    ‖field Q x (f x).1 - field Q x (g x).1 - matrix Q x (f x - g x)‖ ≤ δ * ‖f x - g x‖ := by
  rw [map_sub]
  have t : field Q x (f x).1 - field Q x (g x).1 - (matrix Q x (f x) - matrix Q x (g x)) =
      err Q x (f x).1 - err Q x (g x).1 := by
    change field Q x (f x).1 - field Q x (g x).1 - (matrix Q x (f x) - matrix Q x (g x)) =
      (field Q x (f x).1 - matrix Q x (f x)) - (field Q x (g x).1 - matrix Q x (g x))
    abel
  rw [t]
  apply (d.2.2.2.2 x hx _ _ (h.2 x hx).1 (k.2 x hx).1).trans
  exact mul_le_mul_of_nonneg_left (norm_fst_le (f x - g x)) d.2.1

theorem compare (d : quiet Q K δ r) (h : arc Q r f) (k : arc Q r g) {x : ℝ}
    (hx : x ∈ Icc 0 P) :
    ‖f x - g x‖ ≤ ‖f 0 - g 0‖ * Real.exp ((K+1)*P) := by
  let phi (t : ℝ) := field Q t (f t).1 - field Q t (g t).1
  have u (t) (ht : t ∈ Ico (0:ℝ) P) := Ico_subset_Icc_self ht
  have v (t) (ht : t ∈ Ico (0:ℝ) P) : HasDerivWithinAt (fun x => f x - g x) (phi t) (Ici t) t :=
    ((h.2 t (u t ht)).2.sub (k.2 t (u t ht)).2).hasDerivWithinAt
  have w (t) (ht : t ∈ Ico (0:ℝ) P) :
      ‖phi t‖ ≤ (K+1) * ‖f t - g t‖ + 0 := by
    have a := d.secant h k (u t ht)
    have b := (matrix Q t).le_of_opNorm_le (d.2.2.2.1 _ (u t ht)) (f t - g t)
    have c := norm_le_norm_sub_add (phi t) (matrix Q t (f t - g t))
    change ‖phi t - _‖ ≤ _ at a
    linarith [mul_le_mul_of_nonneg_right d.2.2.1 (norm_nonneg (f t - g t))]
  have b := norm_le_gronwallBound_of_norm_deriv_right_le
    (h.cont.sub k.cont) v (le_refl _) w x hx
  simp only [sub_zero,gronwallBound_ε0] at b
  have a : 0 ≤ K+1 := by linarith [d.1]
  exact b.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 a)) (norm_nonneg _))

theorem agree (d : quiet Q K δ r) (h : arc Q r f) (k : arc Q r g) (a : (f 0).1 = (g 0).1) :
    EqOn f g (Icc 0 P) := by
  intro x hx
  have b := d.compare h k hx
  rw [h.initial_norm k,a,sub_self,norm_zero,zero_mul] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp b)

theorem error (d : quiet Q K δ r) (h : arc Q r f) (k : arc Q r g) :
    ‖f P - g P - transfer Q ((f 0).1 - (g 0).1)‖ ≤
      gronwallBound 0 K (δ * (‖f 0 - g 0‖ * Real.exp ((K+1)*P))) P := by
  let z := response Q ((f 0).1 - (g 0).1)
  let phi (t : ℝ) := field Q t (f t).1 - field Q t (g t).1 - matrix Q t (z t)
  let u (t : ℝ) := f t - g t - z t
  have v (t) (ht : t ∈ Icc (0:ℝ) P) : HasDerivAt u (phi t) t :=
    ((h.2 t ht).2.sub (k.2 t ht).2).sub (response_deriv Q _ t)
  have w (t) (ht : t ∈ Ico (0:ℝ) P) :
      ‖phi t‖ ≤ K * ‖u t‖ + δ * (‖f 0 - g 0‖ * Real.exp ((K+1)*P)) := by
    have a := Ico_subset_Icc_self ht
    have b := (matrix Q t).le_of_opNorm_le (d.2.2.2.1 _ a) (u t)
    have c := (d.secant h k a).trans (mul_le_mul_of_nonneg_left (d.compare h k a) d.2.1)
    have e : phi t = matrix Q t (u t) +
        (field Q t (f t).1 - field Q t (g t).1 - matrix Q t (f t - g t)) := by
      unfold phi u
      rw [map_sub]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add b c)
  have c : ContinuousOn u (Icc 0 P) := fun t ht => (v t ht).continuousAt.continuousWithinAt
  have m : ‖u 0‖ ≤ 0 := by
    unfold u z
    rw [response_zero,h.initial k,sub_self,norm_zero]
  have b := norm_le_gronwallBound_of_norm_deriv_right_le c
    (fun t ht => (v t (Ico_subset_Icc_self ht)).hasDerivWithinAt) m w P (right_mem_Icc.mpr Q.pos.le)
  rw [sub_zero] at b
  exact b

end quiet

def accurate (Q : Profile P) (ε r : ℝ) : Prop :=
  ∀ ⦃f g⦄, arc Q r f → arc Q r g →
    ‖f P - g P - transfer Q ((f 0).1 - (g 0).1)‖ ≤ ε * ‖(f 0).1 - (g 0).1‖

theorem approximable (Q : Profile P) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, accurate Q ε r ∧ ∀ ⦃f g⦄, arc Q r f → arc Q r g →
      (f 0).1 = (g 0).1 → EqOn f g (Icc 0 P) := by
  obtain ⟨K,pK,b⟩ := LinearODE.coefficient_bound (matrix_cont Q) P
  let C := Real.exp ((K+1)*P)
  let U (d : ℝ) := gronwallBound 0 K (d*C) P
  have cu : Continuous U := (gronwallBound_continuous_ε 0 K P).comp (continuous_id.mul continuous_const)
  have a : U 0 < ε := by simpa [U,gronwallBound_ε0] using he
  have n : {d | U d < ε} ∈ 𝓝 (0:ℝ) := cu.continuousAt (Iio_mem_nhds a)
  obtain ⟨l,pl,bl⟩ := Metric.mem_nhds_iff.mp n
  obtain ⟨d,hd,j⟩ := exists_between (lt_min one_pos pl)
  have j1 := (lt_min_iff.mp j).1
  have j2 : U d < ε := bl (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hd] using
    (lt_min_iff.mp j).2)
  obtain ⟨r,hr,w⟩ := (field_flat Q).small (P:=P) hd
  have D : quiet Q K d r := ⟨pK,hd.le,j1.le,fun x hx => b x
    (by rw [abs_of_nonneg hx.1];exact hx.2),w⟩
  refine ⟨r,hr,?_,fun _ _ h k => D.agree h k⟩
  intro f g h k
  apply (D.error h k).trans
  have eq (a : ℝ) : gronwallBound 0 K (d * (a * C)) P = U d * a := by
    unfold U gronwallBound
    split <;> ring
  rw [eq,h.initial_norm k]
  exact mul_le_mul_of_nonneg_right (le_of_lt j2) (norm_nonneg _)

end Phase

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Phase.mirror_rhs
#print axioms ClosedSimilarity.HillReturn.Phase.short.backwards
#print axioms ClosedSimilarity.HillReturn.Flat.small
#print axioms ClosedSimilarity.HillReturn.Phase.rhs_flat
#print axioms ClosedSimilarity.HillReturn.Phase.turn_flat
#print axioms ClosedSimilarity.HillReturn.Phase.arc.reflected
#print axioms ClosedSimilarity.HillReturn.Phase.transfer_apply
#print axioms ClosedSimilarity.HillReturn.Phase.approximable
