import SolitonClassification.HillReturn.Secants

/-! # Symmetric-square reduction, reciprocity and bounded chains -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

namespace Reduction
open Phase
variable {P : ℝ} (Q : Profile P) (v : State)

def path (x : ℝ) : State := (response Q v x).1
def angle (x : ℝ) : ℝ := (response Q v x).2

theorem evol (x : ℝ) : HasDerivAt (path Q v) (lin Q x (path Q v x)) x :=
  (response_deriv Q v x).hfst
theorem rotate (x : ℝ) : HasDerivAt (angle Q v) (twist Q x (path Q v x)) x :=
  (response_deriv Q v x).hsnd

@[simp] theorem path_zero : path Q v 0 = v := by simp [path,response_zero]
@[simp] theorem angle_zero : angle Q v 0 = 0 := by simp [angle,response_zero]

theorem pitch (x : ℝ) : (path Q v x).2.2.2 = v.2.2.2 := by
  have d (t : ℝ) : HasDerivAt (fun s => (path Q v s).2.2.2) 0 t :=
    (evol Q v t).hsnd.hsnd.hsnd
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=x) (fun t _ => d t) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero,path_zero] at e
  exact sub_eq_zero.mp e.symm

/-- A nonsingular change of transverse variables, including at inflections. -/
def G (x : ℝ) :=
  Q.q x^2 * (path Q v x).2.1 - 2*Q.p x*(path Q v x).2.2.1 - 2*Q.q x*(path Q v x).1

def R (x : ℝ) :=
  2*Q.p x*(path Q v x).1 - Q.q x*Q.p x*(path Q v x).2.1 - Q.q x^3*(path Q v x).2.2.1

def W (x : ℝ) := -(7/4)*(path Q v x).2.1

theorem inverse (x : ℝ) :
    Q.p x * G Q v x + Q.q x * R Q v x = -(path Q v x).2.2.1 ∧
    -Q.q x^3 * G Q v x + 2*Q.p x * R Q v x = 2*(path Q v x).1-Q.q x*(path Q v x).2.1 := by
  unfold G R
  constructor
  · linear_combination -(path Q v x).2.2.1 * Q.energy x
  · linear_combination (2*(path Q v x).1-Q.q x*(path Q v x).2.1) * Q.energy x

theorem dG (x) : HasDerivAt (G Q v) (R Q v x) x := by
  have h := evol Q v x
  have a := ((Q.dq x).pow 2).mul h.hsnd.hfst
  have b := ((Q.dp x).const_mul 2).mul h.hsnd.hsnd.hfst
  have c := ((Q.dq x).const_mul 2).mul h.hfst
  apply ((a.sub b).sub c).congr_deriv
  simp only [R,lin,thrust,Pi.pow_apply]
  ring

theorem dR (x) :
    HasDerivAt (R Q v) (W Q v x - v.2.2.2 * Q.q x * Q.p x) x := by
  have h := evol Q v x
  have a := ((Q.dp x).const_mul 2).mul h.hfst
  have b := ((Q.dq x).mul (Q.dp x)).mul h.hsnd.hfst
  have c := ((Q.dq x).pow 3).mul h.hsnd.hsnd.hfst
  apply ((a.sub b).sub c).congr_deriv
  simp only [lin,thrust,Pi.pow_apply,Pi.mul_apply,W,pitch]
  linear_combination (-(7/4)*(path Q v x).2.1 - v.2.2.2 * Q.q x * Q.p x) * Q.energy x

theorem dW (x) :
    HasDerivAt (W Q v) (-(21/4)*Q.q x * (Q.p x * G Q v x + Q.q x * R Q v x)) x := by
  apply ((evol Q v x).hsnd.hfst.const_mul (-(7/4))).congr_deriv
  rw [(inverse Q v x).1]
  simp only [lin]
  ring

/-- The skew third-order concomitant for an arbitrary product of waves. -/
def test (F H : Wave) (x : ℝ) :=
  F.f x * H.f x * W Q v x - Profile.cross F H x * R Q v x +
  (2 * F.y x * H.y x + 21/8 * Q.q x^2 * F.f x * H.f x) * G Q v x

variable {Q} {F H : Wave}

theorem dTest (f : Q.Solves F) (h : Q.Solves H) (x : ℝ) :
    HasDerivAt (test Q v F H) (v.2.2.2 * Q.load F H x) x := by
  have a := ((f.df x).mul (h.df x)).mul (dW Q v x)
  have b := (((f.dy x).mul (h.df x)).add ((f.df x).mul (h.dy x))).mul (dR Q v x)
  have c := (((f.dy x).const_mul 2).mul (h.dy x)).add
    (((((Q.dq x).pow 2).const_mul (21/8)).mul (f.df x)).mul (h.df x))
  apply ((a.sub b).add (c.mul (dG Q v x))).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Profile.hill,Profile.load,Profile.cross]
  ring

theorem transport (f : Q.Solves F) (h : Q.Solves H) :
    test Q v F H P - test Q v F H 0 = v.2.2.2 * Q.drift F H := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun x _ => dTest v f h x) ((continuous_const.mul (Profile.load_cont f h)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  exact e.symm

theorem conserve {x : ℝ} (a : v.2.2.2 = 0) (f : Q.Solves F) (h : Q.Solves H) :
    test Q v F H x = test Q v F H 0 := by
  have d (y : ℝ) : HasDerivAt (test Q v F H) 0 y := by
    simpa only [a,zero_mul] using dTest v f h y
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
    (fun y _ => d y) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at e
  exact sub_eq_zero.mp e.symm

end Reduction

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Reduction
open Phase
variable {P : ℝ} {Q : Profile P} (D : Q.Paired)

/-- Three row functions on the initial section, the equal-slope rows
sharing one even part. -/
def even (v : State) := -(7/4)*v.2.1 + (2*D.m^2 + 21/8) * (v.2.1 - 2*v.1)
def center (v : State) := -(7/4)*v.2.1 + (-2*D.m^2 + 21/8) * (v.2.1 - 2*v.1)
def evenOut (v : State) := -(7/4)*v.2.1 + (2*D.m^2 + 21/8) * (v.2.1 + 2*v.1)
def centerOut (v : State) := -(7/4)*v.2.1 + (-2*D.m^2 + 21/8) * (v.2.1 + 2*v.1)

def detector : Aug →L[ℝ] ℝ where
  toFun v := centerOut D v.1
  map_add' x y := by simp [centerOut];ring
  map_smul' k x := by simp [centerOut];ring
  cont := by unfold centerOut; fun_prop

theorem detector_apply (v : Aug) : detector D v = centerOut D v.1 := rfl

theorem start_rows (v : State) :
    test Q v D.F D.F 0 = even D v + 2*D.m*v.2.2.1 ∧
    test Q v D.G D.G 0 = even D v - 2*D.m*v.2.2.1 ∧
    test Q v D.F D.G 0 = center D v := by
  simp only [test,Profile.cross,W,G,R,even,center,Q.start,Q.start_p,path_zero,
    D.f₀,D.g₀,D.df₀,D.dg₀]
  exact ⟨by ring,by ring,by ring⟩

theorem end_rows (v : State) :
    test Q v D.F D.F P = D.r^2 * (evenOut D (path Q v P) - 2*D.m*(path Q v P).2.2.1) ∧
    test Q v D.G D.G P = D.s^2 * (evenOut D (path Q v P) + 2*D.m*(path Q v P).2.2.1) ∧
    test Q v D.F D.G P = centerOut D (path Q v P) := by
  have i : test Q v D.F D.G P = (D.r * D.s) * centerOut D (path Q v P) := by
    simp only [test,Profile.cross,W,G,R,centerOut,Q.finish,Q.end_p,D.f₁,D.g₁,D.df₁,D.dg₁]
    ring
  rw [D.inv,one_mul] at i
  refine ⟨?_,?_,i⟩ <;>
    simp only [test,Profile.cross,W,G,R,evenOut,Q.finish,Q.end_p,D.f₁,D.g₁,D.df₁,D.dg₁] <;> ring

theorem center_transfer (v : State) :
    detector D (transfer Q v) = center D v + v.2.2.2 * Q.drift D.F D.G := by
  have e := transport v D.f D.g
  rw [(start_rows D v).2.2,(end_rows D v).2.2] at e
  change centerOut D (path Q v P) = _
  linarith

theorem homogeneous (v : State) (a : v.2.2.2 = 0) :
    evenOut D (path Q v P) - 2*D.m*(path Q v P).2.2.1 =
        D.s^2 * (even D v + 2*D.m*v.2.2.1) ∧
    evenOut D (path Q v P) + 2*D.m*(path Q v P).2.2.1 =
        D.r^2 * (even D v - 2*D.m*v.2.2.1) := by
  have i : D.r^2 * D.s^2 = 1 := by rw [←mul_pow,D.inv,one_pow]
  have e := conserve v (x:=P) a D.f D.f
  have h := conserve v (x:=P) a D.g D.g
  rw [(start_rows D v).1,(end_rows D v).1] at e
  rw [(start_rows D v).2.1,(end_rows D v).2.1] at h
  constructor
  · linear_combination D.s^2 * e - (evenOut D (path Q v P) - 2*D.m*(path Q v P).2.2.1) * i
  · linear_combination D.r^2 * h - (evenOut D (path Q v P) + 2*D.m*(path Q v P).2.2.1) * i

theorem even_zero (v : State) (a : v.2.2.2 = 0) (b : v.2.2.1 = 0) (c : (path Q v P).2.2.1 = 0) :
    even D v = 0 := by
  obtain ⟨s,t⟩ := homogeneous D v a
  apply (mul_eq_zero.mp (show (D.r^2 - D.s^2) * even D v = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr (D.small.trans D.large).ne')
  rw [b,c] at s t
  linear_combination s - t

/-- On reversing pairs, only the odd coordinate and the pitch differ initially. -/
def odd (d a : ℝ) : State := (0,0,d,a)
def bias (Q : Profile P) := (transfer Q (odd 0 1)).1.2.2.1

theorem odd_transfer (d a : ℝ) :
    (transfer Q (odd d a)).1.2.2.1 =
      -(D.r^2 + D.s^2)/2 * d + a * bias Q := by
  obtain ⟨s,t⟩ := homogeneous D (odd d 0) rfl
  have u : (transfer Q (odd d 0)).1.2.2.1 = -(D.r^2 + D.s^2)/2 * d := by
    change (path Q (odd d 0) P).2.2.1 = _
    apply mul_left_cancel₀ (show 4*D.m ≠ 0 from mul_ne_zero (by norm_num) D.nonzero)
    simp only [even,odd] at s t ⊢
    linear_combination t - s
  have k : odd d a = odd d 0 + a • odd 0 1 := by ext <;> simp [odd]
  rw [k,map_add,map_smul]
  simp only [Prod.fst_add,Prod.snd_add,u,bias]
  rfl

end Reduction

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Reduction
open Phase
variable {P : ℝ} {Q : Profile P} (D : Q.Paired) (v : State)

theorem reconstruct (x : ℝ) :
    4*D.m^2 * R Q v x =
      D.F.f x * D.F.y x * test Q v D.G D.G x + D.G.f x * D.G.y x * test Q v D.F D.F x -
      Profile.cross D.F D.G x * test Q v D.F D.G x := by
  have w := D.f.wr D.g x
  rw [D.f₀,D.g₀,D.df₀,D.dg₀] at w
  let a := D.F.f x * D.G.y x - D.F.y x * D.G.f x
  have e : a^2 = 4*D.m^2 := by unfold a; rw [w]; ring
  rw [←e]
  unfold a test Profile.cross
  ring

theorem mixed_only (a : v.2.2.2 = 0) (b : v.2.2.1 = 0) (c : (path Q v P).2.2.1 = 0) (x) :
    4*D.m^2 * R Q v x = -Profile.cross D.F D.G x * center D v := by
  rw [reconstruct D v,conserve v a D.g D.g,conserve v a D.f D.f,conserve v a D.f D.g,
    (start_rows D v).1,(start_rows D v).2.1,(start_rows D v).2.2,even_zero D v a b c,b]
  ring

def corrected (Q : Profile P) (v : State) (x : ℝ) :=
  angle Q v x - 5/7*Q.q x^2*R Q v x

theorem dCorrected (a : v.2.2.2 = 0) (x : ℝ) :
    HasDerivAt (corrected Q v) (-(10/7)*Q.q x*Q.p x*R Q v x) x := by
  have t := (((Q.dq x).pow 2).const_mul (5/7)).mul (dR Q v x)
  apply ((rotate Q v x).sub t).congr_deriv
  simp only [twist,thrust,W,pitch,a,Pi.pow_apply]
  ring

/-- Under the two reflecting boundary conditions the same integral which
detects pitch also measures the change in the reconstructed angle. -/
theorem reciprocity (a : v.2.2.2 = 0) (b : v.2.2.1 = 0) (c : (path Q v P).2.2.1 = 0) :
    4*D.m^2 * angle Q v P = 10/7 * center D v * Q.drift D.F D.G := by
  have d (x : ℝ) :
      HasDerivAt (fun t => 4*D.m^2 * corrected Q v t)
        (10/7 * center D v * Q.load D.F D.G x) x := by
    apply ((dCorrected v a x).const_mul (4*D.m^2)).congr_deriv
    unfold Profile.load
    linear_combination -(10/7)*Q.q x*Q.p x * mixed_only D v a b c x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun x _ => d x) ((continuous_const.mul (Profile.load_cont D.f D.g)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have e : R Q v P = 0 := by simp [R,Q.end_p,c]
  have k : R Q v 0 = 0 := by simp [R,Q.start_p,b]
  simpa only [corrected,e,k,angle_zero,mul_zero,sub_zero,Profile.drift] using h.symm

include D in
theorem no_kernel (a : v.2.2.2 = 0) (b : v.2.2.1 = 0) (c : (path Q v P).2.2.1 = 0)
    (w : angle Q v P = 0) : v = 0 := by
  have h := reciprocity D v a b c
  rw [w,mul_zero] at h
  have l : center D v = 0 := (mul_eq_zero.mp
    ((mul_eq_zero.mp h.symm).resolve_right D.drift_pos.ne')).resolve_left (by norm_num)
  have k := even_zero D v a b c
  unfold center at l
  unfold even at k
  have u : v.2.1 - 2*v.1 = 0 := by
    apply (mul_eq_zero.mp (show 4*D.m^2 * (v.2.1 - 2*v.1) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero _ D.nonzero))
    linear_combination k - l
  rw [u] at k
  have i : v.2.1 = 0 := by linarith
  have j : v.1 = 0 := by linarith
  ext <;> simp [i,j,a,b]

end Reduction

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Chains
open Phase Reduction

/-- Successive half oscillations. The index permutation need not have
finite order. The pitch is oriented according to the current extremum. -/
structure Chain {P : ℝ} (Q : Profile P) (r : ℝ) (ι : Type) where
  next : Equiv.Perm ι
  f : ι → ℝ → Aug
  piece : ∀ i, arc Q r (f i)
  matchEnd : ∀ i, (f i P).1 = Phase.flip (f (next i) 0).1
  A : ℝ
  amount : ∀ i, |(f i 0).1.2.2.2| = A

namespace Chain
variable {P : ℝ} {Q : Profile P} {r : ℝ} {ι : Type} (B : Chain Q r ι)

def y (i : ι) := (B.f i 0).1
def a (i : ι) := (B.y i).2.2.2
def d (i : ι) := (B.y i).2.2.1

theorem seam (i) : (B.f i P).1 = Phase.flip (B.y (B.next i)) := B.matchEnd i
theorem previous (i) : (B.f (B.next.symm i) P).1 = Phase.flip (B.y i) := by
  rw [B.seam,Equiv.apply_symm_apply]

theorem a_next (i) : B.a (B.next i) = -B.a i := by
  have k := (B.piece i).pitch (right_mem_Icc.mpr Q.pos.le)
  rw [B.seam] at k
  change -(B.a (B.next i)) = B.a i at k
  exact neg_eq_iff_eq_neg.mp k

theorem a_prev (i) : B.a (B.next.symm i) = -B.a i := by
  have t := B.a_next (B.next.symm i)
  rw [Equiv.apply_symm_apply] at t
  exact neg_eq_iff_eq_neg.mp t.symm

theorem a_abs (i) : |B.a i| = B.A := B.amount i

def opposite (i : ι) := reflect P (B.f (B.next.symm i))

theorem opposite_arc (i) : arc Q r (B.opposite i) := (B.piece _).reflected

theorem opposite_start (i) : (B.opposite i 0).1 = rev (B.y i) := by
  simp [opposite,reflect,B.previous]

theorem opposite_end (i) : (B.opposite i P).1 = mirror (B.y (B.next.symm i)) := by
  simp [opposite,reflect,y]

theorem diff_start (i) :
    (B.f i 0).1 - (B.opposite i 0).1 = odd (2*B.d i) (2*B.a i) := by
  rw [B.opposite_start]
  change B.y i - rev (B.y i) = _
  ext <;> simp [rev,odd,d,a] <;> ring

theorem odd_norm (i) (M : ℝ) (m : |B.d i| ≤ M) :
    ‖(B.f i 0).1 - (B.opposite i 0).1‖ ≤ 2*(M+B.A) := by
  rw [B.diff_start]
  have l := (abs_nonneg _).trans m
  have k : 0 ≤ B.A := (B.a_abs i) ▸ abs_nonneg _
  simp only [odd,Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),B.a_abs,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def rem (i) := B.f i P - B.opposite i P - transfer Q (odd (2*B.d i) (2*B.a i))

theorem rem_bound {ε : ℝ} (h : accurate Q ε r) (e : 0 ≤ ε) (i : ι)
    (M : ℝ) (m : |B.d i| ≤ M) : ‖B.rem i‖ ≤ ε * (2*(M+B.A)) := by
  have t := (h (B.piece i) (B.opposite_arc i)).trans (mul_le_mul_of_nonneg_left (B.odd_norm i M m) e)
  rw [B.diff_start] at t
  exact t

variable (D : Q.Paired)

def c (i) := Reduction.center D (B.y i)
def weighted (i) := B.a i * B.c D i

theorem drift_identity (i) :
    detector D (B.rem i) =
      B.c D (B.next.symm i) - B.c D (B.next i) - 2*B.a i * Q.drift D.F D.G := by
  rw [rem,map_sub,map_sub,center_transfer,detector_apply,detector_apply,B.seam,B.opposite_end]
  simp only [odd,c,centerOut,Reduction.center,Phase.flip,mirror]
  ring

theorem normal_identity (i) :
    (B.rem i).1.2.2.1 =
        B.d (B.next i) + B.d (B.next.symm i) + (D.r^2+D.s^2)*B.d i - 2*B.a i * bias Q := by
  simp only [rem,Prod.fst_sub,Prod.snd_sub,B.seam,B.opposite_end,odd_transfer D]
  simp only [Phase.flip,mirror,d]
  ring

theorem increment (i) :
    B.weighted D (B.next.symm i) + 2*B.A^2 * Q.drift D.F D.G =
      B.weighted D (B.next i) - B.a i * detector D (B.rem i) := by
  rw [weighted,weighted,B.a_prev,B.a_next,B.drift_identity,←B.a_abs i,sq_abs]
  ring

theorem initial_bound (i) : ‖B.y i‖ < r := ((B.piece i).2 0 (left_mem_Icc.mpr Q.pos.le)).1

theorem normal_bounded : BddAbove (range fun i => |B.d i|) := by
  refine ⟨r,?_⟩
  rintro _ ⟨i,rfl⟩
  have h := B.initial_bound i
  simp only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at h
  exact h.2.2.1.le

theorem weighted_bounded : BddAbove (range (B.weighted D)) := by
  refine ⟨B.A * (‖detector D‖ * r),?_⟩
  rintro _ ⟨i,rfl⟩
  have k : |B.a i| = B.A := B.a_abs i
  have e : detector D (Phase.flip (B.y i),0) = -B.c D i := by
    simp only [detector_apply,Phase.flip,c,centerOut,Reduction.center];ring
  have u := (detector D).le_opNorm (Phase.flip (B.y i),0)
  rw [e,norm_neg,Real.norm_eq_abs] at u
  have p : ‖(Phase.flip (B.y i),(0:ℝ))‖ ≤ r := by
    simpa [Prod.norm_def,Phase.flip] using (B.initial_bound i).le
  unfold weighted
  apply (le_abs_self _).trans
  rw [abs_mul,k]
  exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left p (norm_nonneg _)))
    (by rw [←k];exact abs_nonneg _)

end Chain
end Chains

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Chains
open Phase Reduction
variable {P : ℝ} {Q : Profile P} {r : ℝ} {ι : Type} [Nonempty ι]

/-- A bounded observable cannot have a uniform positive jump, even on
a doubly infinite chain. -/
theorem jump (σ : Equiv.Perm ι) {c : ι → ℝ} (u : BddAbove (range c)) (x y : ℝ)
    (h : ∀ i, c (σ.symm i) + x ≤ c (σ i) + y) : x ≤ y := by
  have k : sSup (range c) ≤ sSup (range c) + y - x := by
    apply csSup_le (range_nonempty c)
    rintro _ ⟨i,rfl⟩
    have t := h (σ i)
    rw [Equiv.symm_apply_apply] at t
    have b : c (σ (σ i)) ≤ sSup (range c) := le_csSup u (mem_range_self (σ (σ i)))
    linarith
  linarith

namespace Chain
variable (B : Chain Q r ι) (D : Q.Paired)

def M := sSup (range fun i => |B.d i|)

omit [Nonempty ι] in
theorem bound (i) : |B.d i| ≤ B.M := le_csSup B.normal_bounded (mem_range_self i)

theorem M_nonneg : 0 ≤ B.M := (abs_nonneg _).trans (B.bound (Classical.arbitrary ι))

theorem A_nonneg : 0 ≤ B.A := by
  rw [←B.a_abs (Classical.arbitrary ι)]
  exact abs_nonneg _

theorem pitch_cost {ε : ℝ} (h : accurate Q ε r) (e : 0 ≤ ε) :
    Q.drift D.F D.G * B.A ≤ ‖detector D‖ * ε * (B.M + B.A) := by
  have k : 2*B.A^2 * Q.drift D.F D.G ≤ B.A * (‖detector D‖ * (ε * (2*(B.M+B.A)))) := by
    apply jump B.next (B.weighted_bounded D)
    intro i
    rw [B.increment]
    apply sub_le_iff_le_add'.mpr
    have t := (detector D).le_opNorm (B.rem i)
    have a := t.trans (mul_le_mul_of_nonneg_left (B.rem_bound h e i B.M (B.bound i)) (norm_nonneg _))
    rw [Real.norm_eq_abs] at a
    have v := mul_le_mul_of_nonneg_left a (abs_nonneg (B.a i))
    rw [←abs_mul,B.a_abs] at v
    linarith [(abs_le.mp v).1]
  rcases B.A_nonneg.eq_or_lt with a|a
  · rw [←a,mul_zero,add_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) e) B.M_nonneg
  · apply le_of_mul_le_mul_left _ (show 0 < 2*B.A from by positivity)
    linarith

theorem normal_cost {ε : ℝ} (h : accurate Q ε r) (e : 0 ≤ ε) :
    (D.r^2 + D.s^2 - 2) * B.M ≤ 2*|bias Q| *B.A + 2*ε*(B.M+B.A) := by
  have p : 0 < D.r^2+D.s^2 := by linarith [D.sum_gap]
  let C := 2*B.M + 2*|bias Q| *B.A + 2*ε*(B.M+B.A)
  have k : B.M ≤ C / (D.r^2+D.s^2) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    rw [le_div_iff₀ p,mul_comm,←abs_of_pos p,←abs_mul]
    have a := B.rem_bound h e i B.M (B.bound i)
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at a
    have t := a.1.2.2.1
    rw [B.normal_identity D] at t
    have b := B.bound (B.next i)
    have d := B.bound (B.next.symm i)
    have z : |2 * B.a i * bias Q| ≤ 2 * |bias Q| * B.A := by
      rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),B.a_abs]; exact le_of_eq (by ring)
    unfold C
    rw [abs_le] at t b d z ⊢
    constructor <;> linarith
  have u := (le_div_iff₀ p).mp k
  unfold C at u
  linarith

end Chain

theorem eliminate {g I N b A M ε : ℝ}
    (pg : 0 < g) (pI : 0 < I) (_n : 0 ≤ N) (j : 0 ≤ b)
    (p : 0 ≤ A) (m : 0 ≤ M)
    (tiny : (2*I + (g+2*b)*N)*ε < g*I)
    (hp : I*A ≤ N*ε*(M+A))
    (hn : g*M ≤ 2*b*A + 2*ε*(M+A)) : M = 0 ∧ A = 0 := by
  have k : g*I*(M+A) ≤ (2*I + (g+2*b)*N)*ε*(M+A) := by
    linear_combination I * hn + (g+2*b) * hp
  by_cases h : 0 < M + A
  · exact False.elim ((mul_lt_mul_of_pos_right tiny h).not_ge k)
  constructor <;> linarith

variable (D : Q.Paired)

theorem bounded_rigidity (Q : Profile P) :
    ∃ r > 0, ∀ {ι : Type} [Nonempty ι] (B : Chain Q r ι), B.A = 0 ∧
      (∀ i, B.d i = 0) ∧ (∀ i, EqOn (B.f i) (B.opposite i) (Icc 0 P)) := by
  obtain ⟨D⟩ := Q.paired
  let g := D.r^2+D.s^2-2
  let I := Q.drift D.F D.G
  let c := 2*I+(g+2*|bias Q|)*‖detector D‖
  have pg : 0 < g := sub_pos.mpr D.sum_gap
  have pI : 0 < I := D.drift_pos
  have pc : 0 < c := by unfold c; positivity
  let ε := g*I/(2*c)
  have e : 0 < ε := by unfold ε; positivity
  have t : c*ε < g*I := by
    unfold ε
    field_simp
    linarith
  obtain ⟨r,hr,h,k⟩ := approximable Q e
  refine ⟨r,hr,?_⟩
  intro ι inst B
  obtain ⟨a,b⟩ := eliminate pg pI (norm_nonneg (detector D)) (abs_nonneg (bias Q))
    B.A_nonneg B.M_nonneg t (B.pitch_cost D h e.le) (B.normal_cost D h e.le)
  have z (i) : B.d i = 0 := abs_nonpos_iff.mp ((B.bound i).trans_eq a)
  refine ⟨b,z,fun i => k (B.piece i) (B.opposite_arc i) ?_⟩
  have y : B.a i = 0 := abs_eq_zero.mp ((B.a_abs i).trans b)
  apply sub_eq_zero.mp
  rw [B.diff_start,z,y]
  simp [odd]

end Chains

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Reduction.inverse
#print axioms ClosedSimilarity.HillReturn.Reduction.transport
#print axioms ClosedSimilarity.HillReturn.Reduction.center_transfer
#print axioms ClosedSimilarity.HillReturn.Reduction.odd_transfer
#print axioms ClosedSimilarity.HillReturn.Reduction.even_zero
#print axioms ClosedSimilarity.HillReturn.Reduction.reciprocity
#print axioms ClosedSimilarity.HillReturn.Reduction.no_kernel
#print axioms ClosedSimilarity.HillReturn.Chains.Chain.increment
#print axioms ClosedSimilarity.HillReturn.Chains.Chain.normal_identity
#print axioms ClosedSimilarity.HillReturn.Chains.bounded_rigidity
