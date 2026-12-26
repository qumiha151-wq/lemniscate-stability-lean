import LengthGrowth.LongChords.DoubleAverage

/-! # Spatial estimates for averaged chords at finite frequency -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

/-- g is an arclength majorant, r an absolute flux majorant, and a the
corresponding quadratic cost. q denotes transport. The same hypotheses work
in each Cartesian coordinate. -/
structure Frame (h ε C d : ℝ) where
  ep : 0<ε
  rad : ε≤h
  small : h≤1
  bound : 1≤C
  X : ℝ → ℝ
  Z : ℝ → ℝ
  V : ℝ → ℝ
  B : ℝ → ℝ
  R : ℝ → ℝ
  q : ℝ → ℝ
  U₀ : ℝ → ℝ
  U₁ : ℝ → ℝ
  g : ℝ → ℝ
  r : ℝ → ℝ
  a : ℝ → ℝ
  xper : Periodic X
  aper : Periodic a
  trper : Periodic (fun s => |deriv q s|)
  cZ : Continuous Z
  cB : Continuous (deriv B)
  cV : Continuous (deriv V)
  cR : Continuous R
  cq : Continuous (deriv q)
  c₀ : Continuous U₀
  c₁ : Continuous (deriv U₁)
  cg : Continuous g
  cr : Continuous r
  ca : Continuous a
  dx : ∀ x, HasDerivAt X (Z x) x
  dB : Differentiable ℝ B
  dV : Differentiable ℝ V
  dq : Differentiable ℝ q
  du : Differentiable ℝ U₁
  tangent : ∀ x,Z x=V x+ε*deriv B x+R x
  c0 : ∀ x,0≤g x
  r0 : ∀ x,0≤r x
  a0 : ∀ x,0≤a x
  cost : ∀ x,r x^2≤g x*a x
  mass : ∀ x,avg (2*h) g x≤C
  budget : total a≤d
  transport : total (fun x => |deriv q x|)≤d
  zbd : ∀ x,|Z x|≤g x
  vbd : ∀ x,|V x|≤C
  bbd : ∀ x,|B x|≤C
  slope : ∀ x,|deriv V x|≤r x
  error : ∀ x,|R x|≤ε*r x
  ub0 : ∀ x,|U₀ x|≤r x
  ub1 : ∀ x,|U₁ x|≤r x

namespace Frame
variable (w : Frame h ε C d)

def Y := secant h w.X
def P := avg h w.Y
def speed (x : ℝ) := w.q x*w.Z x+w.U₀ x+ε*deriv w.U₁ x
def flux := avg h (avg h w.speed)
def localCost := avg (2*h) w.r
def localTV := avg (2*h) (fun x => |deriv w.q x|)
def rangeCost (s : ℝ) := 4*w.localCost s+2*C*(ε/h^2)

theorem cX : Continuous w.X := continuous_iff_continuousAt.mpr fun x => (w.dx x).continuousAt
theorem cY : Continuous w.Y := secant_cont w.cX _
theorem cP : Continuous w.P := avg_cont w.cY _
theorem cSpeed : Continuous w.speed := ((w.dq.continuous.mul w.cZ).add w.c₀).add (continuous_const.mul w.c₁)
theorem cFlux : Continuous w.flux := avg_cont (avg_cont w.cSpeed _) _
theorem cLocal : Continuous w.localCost := avg_cont w.cr _
theorem cTV : Continuous w.localTV := avg_cont w.cq.abs _
theorem cRange : Continuous w.rangeCost :=
  (continuous_const.mul w.cLocal).add continuous_const

theorem perY : Periodic w.Y := by
  intro x
  simp only [Y,secant,add_right_comm x 1,w.xper _]

theorem perP : Periodic w.P := avg_per w.perY _

theorem y_avg : w.Y=avg h w.Z := secant_avg w.cZ w.dx _
theorem dy (s : ℝ) : HasDerivAt w.P (secant h w.Y s) s := avg_prime w.cY _ _

theorem hpos (w : Frame h ε C d) : 0<h := w.ep.trans_le w.rad
theorem cpos (w : Frame h ε C d) : 0<C := zero_lt_one.trans_le w.bound

theorem local_pos (s) : 0≤w.localCost s :=
  avg_nonneg (mul_pos (by norm_num) w.hpos) w.r0 s

theorem tv_pos (s) : 0≤w.localTV s :=
  avg_nonneg (mul_pos (by norm_num) w.hpos) (fun _ => abs_nonneg _) s

theorem range_pos (s) : 0≤w.rangeCost s := by
  have := w.local_pos s
  have := w.cpos
  have := w.ep
  unfold rangeCost
  positivity

theorem local_budget : total (fun x => w.localCost x^2)≤C*d := by
  have p := mul_pos (by norm_num : (0:ℝ)<2) w.hpos
  have v := total_mon (show Continuous (fun x => w.localCost x^2) from w.cLocal.pow 2)
    (show Continuous (fun x => C*avg (2*h) w.a x) from continuous_const.mul (avg_cont w.ca _))
    (fun x => avg_square p w.cpos w.cr w.cg w.ca w.c0 w.a0 w.cost (w.mass x))
  rw [total_scale,total_avg p w.ca w.aper] at v
  exact v.trans (mul_le_mul_of_nonneg_left w.budget w.cpos.le)

theorem tv_budget : total w.localTV≤d := by
  unfold localTV
  rw [total_avg (mul_pos (by norm_num) w.hpos) w.cq.abs w.trper]
  exact w.transport

end Frame

end Recovery

end

/-! ## An integrated bound for the local slope error -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

theorem dpos (w : Frame h ε C d) : 0≤d := by
  have v := total_mon (continuous_const (y:=0)) w.ca w.a0
  rw [total_const] at v
  exact v.trans w.budget

theorem range_budget :
    total (fun x => w.rangeCost x^2) ≤ 32*C*d+8*C^2*(ε^2/h^4) := by
  have u : Continuous (fun x => w.localCost x^2) := w.cLocal.pow 2
  have r : Continuous (fun x => 32*w.localCost x^2) := continuous_const.mul u
  have l := total_mon (show Continuous (fun x => w.rangeCost x^2) from w.cRange.pow 2)
    (show Continuous (fun x => 32*w.localCost x^2+8*C^2*(ε^2/h^4)) from r.add continuous_const) (by
      intro x
      unfold rangeCost
      rw [show ε^2/h^4=(ε/h^2)^2 by rw [div_pow];ring]
      linarith only [sq_nonneg (4*w.localCost x-2*C*(ε/h^2))])
  rw [total_add r continuous_const,total_const,total_scale] at l
  linarith only [l,w.local_budget]

theorem z_avg (i : y∈Icc x (x+h)) :
    avg h (fun t => |w.Z t|) y≤2*C :=
  (avg_mon w.hpos w.cZ.abs w.cg (fun _ _ => w.zbd _)).trans
    ((local_mass w.hpos w.cg w.c0 i).trans (mul_le_mul_of_nonneg_left (w.mass x) (by norm_num)))

theorem y_abs (s) : |w.Y s|≤2*C := by
  rw [w.y_avg]
  exact (avg_abs w.hpos _ s).trans (w.z_avg (left_mem_Icc.mpr (le_add_of_nonneg_right w.hpos.le)))

theorem p_abs (s) : |w.P s|≤2*C := by
  apply (avg_abs w.hpos _ s).trans
  exact (avg_mon w.hpos w.cY.abs continuous_const (fun y _ => w.y_abs y)).trans_eq
    (avg_const w.hpos _ _)

include w in
theorem increment (i : Continuous g) (j : ∀ x,HasDerivAt f (g x) x)
    (m : Continuous u) (n : ∀ t,0≤u t) (b : ∀ t,|g t|≤u t) (l : y∈Icc x (x+2*h)) :
    |f y-f x|≤2*h*avg (2*h) u x := by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => j s)
    (i.intervalIntegrable x y),avg,mul_div_cancel₀ _ (mul_pos (by norm_num) w.hpos).ne']
  have v : |∫ s in x..y,g s| ≤ ∫ s in x..y,|g s| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f:=g) (μ:=volume) l.1
  exact v.trans ((intervalIntegral.integral_mono_on l.1 (i.abs.intervalIntegrable _ _)
    (m.intervalIntegrable _ _) (fun t _ => b t)).trans
    (intervalIntegral.integral_mono_interval le_rfl l.1 l.2 (Eventually.of_forall n)
      (m.intervalIntegrable _ _)))

end Frame
end Recovery

end

/-! ## Accuracy of both the secant and the double average -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

theorem box_inside (i : y∈Icc x (x+h)) (j : s∈Icc y (y+h)) : s∈Icc x (x+2*h) :=
  ⟨i.1.trans j.1,by linarith only [i.2,j.2]⟩

theorem nearV (i : y∈Icc x (x+h)) :
    |avg h w.V y-w.V x|≤2*h*w.localCost x :=
  avg_close w.hpos w.dV.continuous fun _ j => w.increment w.cV
    (fun t => (w.dV t).hasDerivAt) w.cr w.r0 w.slope (box_inside i j)

theorem nearR (i : y∈Icc x (x+h)) :
    |avg h w.R y|≤2*h*w.localCost x := by
  have m := avg_mon w.hpos w.cR.abs
    (show Continuous (fun t => ε*w.r t) from continuous_const.mul w.cr)
    (x:=y) (fun z _ => w.error z)
  rw [avg_scale] at m
  apply (avg_abs w.hpos _ _).trans (m.trans _)
  have k := local_mass w.hpos w.cr w.r0 i
  change avg h w.r y≤2*w.localCost x at k
  linarith only [mul_le_mul_of_nonneg_left k w.ep.le,
    mul_le_mul_of_nonneg_right w.rad (w.local_pos x)]

theorem corr (y : ℝ) :
    |ε*avg h (deriv w.B) y|≤2*C*(ε/h) := by
  rw [←secant_avg w.cB (fun x => (w.dB x).hasDerivAt),secant,abs_mul,abs_of_pos w.ep,
    abs_div,abs_of_pos w.hpos]
  have m : |w.B (y+h)-w.B y|≤2*C :=
    by linarith only [abs_sub (w.B (y+h)) (w.B y),w.bbd (y+h),w.bbd y]
  have := w.hpos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right m w.ep.le]

theorem y_close (i : y∈Icc x (x+h)) :
    |w.Y y-w.V x|≤h*w.rangeCost x := by
  have l : w.Z=fun z => w.V z+ε*deriv w.B z+w.R z := funext w.tangent
  have m : Continuous (fun t => ε*deriv w.B t) := continuous_const.mul w.cB
  have r : h*w.rangeCost x=2*h*w.localCost x+2*C*(ε/h)+2*h*w.localCost x := by
    have p := w.hpos
    unfold rangeCost
    field_simp
    ring
  rw [w.y_avg,l,avg_add (show Continuous (fun t => w.V t+ε*deriv w.B t) from w.dV.continuous.add m) w.cR,avg_add w.dV.continuous m,
    avg_scale,r]
  rw [show avg h w.V y+ε*avg h (deriv w.B) y+avg h w.R y-w.V x=
    avg h w.V y-w.V x+ε*avg h (deriv w.B) y+avg h w.R y by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (w.nearV i) (w.corr y))) (w.nearR i))

theorem p_close (x) : |w.P x-w.V x|≤h*w.rangeCost x :=
  avg_close w.hpos w.cY (fun _ i => w.y_close i)

theorem dp_coarse (x) : |secant h w.Y x|≤4*C/h := by
  rw [secant,abs_div,abs_of_pos w.hpos]
  exact div_le_div_of_nonneg_right (by
    linarith only [abs_sub (w.Y (x+h)) (w.Y x),w.y_abs (x+h),w.y_abs x]) w.hpos.le

theorem dp_fine (x) : |secant h w.Y x|≤2*w.rangeCost x := by
  have l := le_add_of_nonneg_right (a:=x) w.hpos.le
  rw [secant,abs_div,abs_of_pos w.hpos,div_le_iff₀ w.hpos]
  linarith only [abs_sub_le (w.Y (x+h)) (w.V x) (w.Y x),
    abs_sub_comm (w.V x) (w.Y x),w.y_close (right_mem_Icc.mpr l),w.y_close (left_mem_Icc.mpr l)]

end Frame
end Recovery

end

/-! ## Double averaging of a force and of its spatial derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

theorem local_bound (i : y∈Icc x (x+h)) (j : Continuous f) (e : ∀ t,|f t|≤w.r t) :
    |avg h f y|≤2*w.localCost x :=
  (avg_abs w.hpos _ _).trans ((avg_mon w.hpos j.abs w.cr (fun _ _ => e _)).trans
    (local_mass w.hpos w.cr w.r0 i))

theorem avg_bound (p : 0<h) (j : Continuous f) (i : ∀ y∈Icc x (x+h),|f y|≤m) :
    |avg h f x|≤m :=
  (avg_abs p _ _).trans ((avg_mon p j.abs continuous_const i).trans_eq (avg_const p _ _))

theorem u0 (x) : |avg h (avg h w.U₀) x|≤2*w.localCost x :=
  avg_bound w.hpos (avg_cont w.c₀ _) fun _ i => w.local_bound i w.c₀ w.ub0

theorem average_secant (j : Continuous f) (h : ℝ) :
    avg h (secant h f)=secant h (avg h f) := by
  funext x
  simp only [avg,secant,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun y => f (y+h)) from j.comp (continuous_id.add continuous_const)
      ).intervalIntegrable _ _) (j.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,sub_div]

theorem u1 (x) : |ε*avg h (avg h (deriv w.U₁)) x|≤4*w.localCost x := by
  rw [←secant_avg w.c₁ (fun t => (w.du t).hasDerivAt),average_secant w.du.continuous,
    secant,abs_mul,abs_of_pos w.ep,abs_div,abs_of_pos w.hpos,←mul_div_assoc,div_le_iff₀ w.hpos]
  have l := le_add_of_nonneg_right (a:=x) w.hpos.le
  have m : |avg h w.U₁ (x+h)-avg h w.U₁ x|≤4*w.localCost x := by
    linarith only [abs_sub (avg h w.U₁ (x+h)) (avg h w.U₁ x),
      w.local_bound (right_mem_Icc.mpr l) w.du.continuous w.ub1,
      w.local_bound (left_mem_Icc.mpr l) w.du.continuous w.ub1]
  linarith only [mul_le_mul_of_nonneg_left m w.ep.le,
    mul_le_mul_of_nonneg_right w.rad (w.local_pos x)]

end Frame
end Recovery

end

/-! ## The transport commutator uses only total variation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

def adv (t : ℝ) := w.q t*w.Z t

theorem adv_cont : Continuous w.adv := w.dq.continuous.mul w.cZ

theorem deviation (i : y∈Icc x (x+h)) :
    |avg h w.adv y-w.q x*avg h w.Z y|≤2*h*w.localTV x*(2*C) := by
  let b := 2*h*w.localTV x
  have k := w.hpos
  have n := w.tv_pos x
  have g : 0≤b := by unfold b;positivity
  have v : Continuous (fun t => w.q x*w.Z t) := continuous_const.mul w.cZ
  rw [←avg_scale,avg_diff w.adv_cont v]
  apply (avg_abs k _ _).trans
  have a : Continuous (fun t => |w.adv t-w.q x*w.Z t|) := (w.adv_cont.sub v).abs
  have d : Continuous (fun t => b* |w.Z t|) := continuous_const.mul w.cZ.abs
  apply le_trans (b:=avg h (fun t => b* |w.Z t|) y)
  · apply avg_mon k a d
    intro t j
    rw [adv,←sub_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact w.increment w.cq (fun t => (w.dq t).hasDerivAt) w.cq.abs
      (fun _ => abs_nonneg _) (fun _ => le_rfl) (box_inside i j)
  rw [avg_scale]
  exact mul_le_mul_of_nonneg_left (w.z_avg i) g

theorem commutator (x : ℝ) :
    |avg h (avg h w.adv) x-w.q x*w.P x|≤2*h*w.localTV x*(2*C) := by
  unfold P
  rw [w.y_avg,←avg_scale,avg_diff (avg_cont w.adv_cont _)
    (show Continuous (fun t => w.q x*avg h w.Z t) from continuous_const.mul (avg_cont w.cZ _))]
  exact avg_bound w.hpos ((avg_cont w.adv_cont _).sub (continuous_const.mul (avg_cont w.cZ _)))
    (fun _ i => w.deviation i)

theorem flux_eq (x) : w.flux x=avg h (avg h w.adv) x+
    avg h (avg h w.U₀) x+ε*avg h (avg h (deriv w.U₁)) x := by
  have c : Continuous (fun t => ε*deriv w.U₁ t) := continuous_const.mul w.c₁
  have e : w.speed=fun t => w.adv t+w.U₀ t+ε*deriv w.U₁ t := rfl
  have m : Continuous (fun t => w.adv t+w.U₀ t) := w.adv_cont.add w.c₀
  have b : avg h w.speed=fun x => avg h w.adv x+avg h w.U₀ x+ε*avg h (deriv w.U₁) x := by
    funext y
    rw [e,avg_add m c,avg_add w.adv_cont w.c₀,avg_scale]
  unfold flux
  rw [b,avg_add (show Continuous (fun x => avg h w.adv x+avg h w.U₀ x) from
    (avg_cont w.adv_cont _).add (avg_cont w.c₀ _)) (show Continuous (fun t =>
    ε*avg h (deriv w.U₁) t) from continuous_const.mul (avg_cont w.c₁ _)),
    avg_add (avg_cont w.adv_cont _) (avg_cont w.c₀ _),avg_scale]

theorem flux_error (x) : |w.flux x-w.q x*w.P x|≤2*h*w.localTV x*(2*C)+6*w.localCost x := by
  rw [w.flux_eq,add_sub_right_comm,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add (w.commutator x) (w.u0 x)))
    (w.u1 x))
  linarith only

end Frame
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frame.local_budget
#print axioms LengthGrowth.LongChords.Recovery.Frame.tv_budget
#print axioms LengthGrowth.LongChords.Recovery.Frame.range_budget
#print axioms LengthGrowth.LongChords.Recovery.Frame.p_abs
#print axioms LengthGrowth.LongChords.Recovery.Frame.y_close
#print axioms LengthGrowth.LongChords.Recovery.Frame.p_close
#print axioms LengthGrowth.LongChords.Recovery.Frame.dp_fine
#print axioms LengthGrowth.LongChords.Recovery.Frame.u0
#print axioms LengthGrowth.LongChords.Recovery.Frame.u1
#print axioms LengthGrowth.LongChords.Recovery.Frame.flux_error
