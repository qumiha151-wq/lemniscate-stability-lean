import Migration.DirectBuffer
import Lean.Util.CollectAxioms

/-! # A curvature-dependent square for the normal Jacobi form

The variables are normalized as in `Migration.DirectIdentity`. In the
scaled spatial derivative D we have Du = t, Dt = j, Dx = y and Dy = z.
The hypothesis on t² is the conclusion of `BoxBound.slope_sq` in
`Migration.DirectBox`. The pointwise identities yield a periodic integral bound and a smaller
scale for both the reference matrix and the buffered angle.
-/

noncomputable section
namespace MigrationGeometry.Reflect
set_option maxHeartbeats 1600000

open MigrationGeometry.NormalJacobi
open MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square (quadraticRate)

def d (u : ℝ) := 1/500 + (u^2-2/5)^2/5
def d₁ (u : ℝ) := 4/5*u*(u^2-2/5)
def d₂ (u : ℝ) := 4/5*(3*u^2-2/5)
def b (u : ℝ) := 5/4*u^2+d u
def c (u t : ℝ) := (u-d₁ u)*t
def bRate (u t : ℝ) := (5/2*u+d₁ u)*t
def cRate (u t j : ℝ) := (1-d₂ u)*t^2+(u-d₁ u)*j

def potential (u t j : ℝ) :=
  5/16*u^4 + 5/2*d u*u^2 + (d u)^2 + (d₂ u-1/2)*t^2 - (u-d₁ u)*j

theorem square_identity (u t j x y z : ℝ) :
    reducedForm u t x y z =
      potential u t j*x^2 - 2*d u*y^2 - (z+b u*x)^2 +
        quadraticRate 0 (b u) (c u t) 0 (bRate u t) (cRate u t j) x y z := by
  unfold reducedForm quadraticRate potential b c bRate cRate
  ring

theorem diagonal (u t j : ℝ) :
    (1-t^2/2+5/4*u^4+cRate u t j-(b u)^2 = 1-potential u t j) ∧
    (bRate u t+c u t-7/2*u*t = 0) ∧
    (-(5/2)*u^2+2*b u = 2*d u) := by
  unfold potential b c bRate cRate
  exact ⟨by ring,by ring,by ring⟩

/-- Maximize first over j. The remaining expression is affine in s = t². -/
private def upper (x s : ℝ) :=
  5/16*x^4 + 5/2*d x*x^2 + (d x)^2 + (d₂ x-1/2)*s + (x-d₁ x)*(27/40)

/-- Both endpoint deficits factor into polynomials positive on [0,1]. -/
private theorem lower_endpoint {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    upper x 0 ≤ 106747/125000 := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx'
  apply sub_nonneg.mp
  rw [show 106747/125000-upper x 0 = (1-x)/100000 *
       (70234+(1-x)*(15048+11230*x)+42770*x^3+47600*x^4+
         47600*x^5+4000*x^6+4000*x^7) by unfold upper d d₁ d₂; ring]
  positivity

private theorem upper_endpoint {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    upper x (27/20*(1-x)) ≤ 106747/125000 := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx'
  apply sub_nonneg.mp
  rw [show 106747/125000-upper x (27/20*(1-x)) = (1-x)/100000 *
       (2904+(1-x)*(65568*x+(1-x)*(193078+316770*x+170800*x^2+
         67600*x^3+12000*x^4+4000*x^5))) by unfold upper d d₁ d₂; ring]
  positivity

private theorem bound_right {u t j : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1)
    (hj : |j| ≤ 27/40) (ht : t^2 ≤ 27/20*(1-u)) :
    potential u t j ≤ 106747/125000 := by
  have s : 0 ≤ u-d₁ u := by
    have h : 0 ≤ 1-u := sub_nonneg.mpr hi
    rw [show u-d₁ u = u*(13/25+4/5*(1-u)*(1+u)) by unfold d₁; ring]
    positivity
  have p : potential u t j ≤ upper u (t^2) := by
    unfold potential upper
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hj).1 s]
  apply p.trans
  rcases le_total (d₂ u-1/2) 0 with h|h
  · refine le_trans ?_ (lower_endpoint lo hi)
    unfold upper
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)]
  · refine le_trans ?_ (upper_endpoint lo hi)
    unfold upper
    linarith only [mul_le_mul_of_nonneg_left ht h]

theorem box_potential {u t j : ℝ} (hu : |u| ≤ 1) (hj : |j| ≤ 27/40)
    (ht : t^2 ≤ 27/20*(1-|u|)) :
    potential u t j ≤ 106747/125000 := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at hu ht
    exact bound_right h hu hj ht
  · rw [abs_of_nonpos h] at hu ht
    rw [show potential u t j = potential (-u) t (-j) by
      unfold potential d d₁ d₂; ring]
    exact bound_right (neg_nonneg.mpr h) hu (by rw [abs_neg]; exact hj) ht

/-- Retain the two 1/250 margins of the matrix criterion at rate 43/50. -/
theorem margins {u t j : ℝ} (hu : |u| ≤ 1) (hj : |j| ≤ 27/40)
    (ht : t^2 ≤ 27/20*(1-|u|)) :
    1/250 ≤ 43/50-t^2/2+5/4*u^4+cRate u t j-(b u)^2 ∧
    bRate u t+c u t-7/2*u*t = 0 ∧ 1/250 ≤ -(5/2)*u^2+2*b u := by
  obtain ⟨i,e,f⟩ := diagonal u t j
  refine ⟨?_,e,?_⟩
  · linarith only [i,box_potential hu hj ht]
  · rw [f,d]
    linarith only [sq_nonneg (u^2-2/5)]

theorem improved_rate {u t j : ℝ} (hu : |u| ≤ 1) (hj : |j| ≤ 27/40)
    (ht : t^2 ≤ 27/20*(1-|u|)) (x y z : ℝ) :
    reducedForm u t x y z ≤
      106747/125000*x^2 - 1/250*y^2 - (z+b u*x)^2 +
        quadraticRate 0 (b u) (c u t) 0 (bRate u t) (cRate u t j) x y z := by
  rw [square_identity u t j x y z]
  have lo : 1/250 ≤ 2*d u := by
    unfold d
    linarith only [sq_nonneg (u^2-2/5)]
  linarith only [mul_le_mul_of_nonneg_right (box_potential hu hj ht) (sq_nonneg x),
    mul_le_mul_of_nonneg_right lo (sq_nonneg y)]

end MigrationGeometry.Reflect
#print axioms MigrationGeometry.Reflect.square_identity
#print axioms MigrationGeometry.Reflect.diagonal
#print axioms MigrationGeometry.Reflect.box_potential
#print axioms MigrationGeometry.Reflect.margins
#print axioms MigrationGeometry.Reflect.improved_rate

open Set Filter Metric
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open PhysicalModes GeometricRate MigrationGeometry
variable {k : ℝ} {f : ℝ → ℝ}

def ratio : ℝ := 26/27

theorem ratio_pos : 0<ratio := by norm_num [ratio]

theorem gain : ratio^4 < 43/50 := by norm_num [ratio]

def rescale (u : ModelField k) (n : ℕ) : ModelField (ratio*k) where
  val x := u.val x/ratio^n
  grad x := u.grad x/ratio^(n+1)
  rate x := by
    apply ((u.rate x).div_const _).congr_deriv
    have := ratio_pos
    rw [pow_succ]
    field_simp
  cont := u.cont.div_const _
  per x := by simp only [u.per x]

def weightB (u : ModelField k) : ModelField k where
  val x := Reflect.b (u.val x)
  grad x := Reflect.bRate (u.val x) (u.grad x)
  rate x := by
    unfold Reflect.b Reflect.d Reflect.bRate Reflect.d₁
    have h := u.rate x
    apply (((h.pow 2).const_mul (5/4)).add
      (((((h.pow 2).sub_const (2/5)).pow 2).div_const 5).const_add (1/500))).congr_deriv
    norm_num
    ring
  cont := by
    have a := u.continuous_val
    have b := u.cont
    unfold Reflect.bRate Reflect.d₁
    fun_prop
  per x := by simp only [u.per x]

def weightC (u t : ModelField k) (w : u.grad=t.val) : ModelField k where
  val x := Reflect.c (u.val x) (t.val x)
  grad x := Reflect.cRate (u.val x) (t.val x) (t.grad x)
  rate x := by
    have h := u.rate x
    unfold Reflect.c Reflect.cRate Reflect.d₁ Reflect.d₂
    apply ((h.sub ((h.const_mul (4/5)).mul ((h.pow 2).sub_const (2/5)))).mul
      (t.rate x)).congr_deriv
    rw [w]
    norm_num
    ring
  cont := by
    have a := u.continuous_val
    have b := t.continuous_val
    have c := t.cont
    unfold Reflect.cRate Reflect.d₁ Reflect.d₂
    fun_prop
  per x := by simp only [u.per x,t.per x]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.gain

open Set Filter Metric
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open PhysicalModes GeometricRate MigrationGeometry
variable {k : ℝ} {f : ℝ → ℝ}

theorem scaled {x a b : ℝ} {n : ℕ} (hx : |x|≤a) (h : a≤b*ratio^n) :
    |x/ratio^n|≤b := by
  have rp := pow_pos ratio_pos n
  rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
  exact hx.trans h

theorem weight_bound {u : ℝ} (h : |u|≤1) : |Reflect.b u/ratio^2|≤7 := by
  have a : u^2 ≤ 1 := by nlinarith [sq_abs u,abs_nonneg u]
  have q : (u^2-2/5)^2≤1 := by nlinarith [sq_nonneg u]
  refine scaled (a:=2) ?_ (by norm_num [ratio])
  unfold Reflect.b Reflect.d
  rw [abs_of_nonneg (by positivity)]
  linarith only [q,a]

theorem scaled_matrix {u t j : ℝ} (a : |u|≤1) (b : |j|≤27/40)
    (c : t^2≤27/20*(1-|u|)) :
    let v := u/ratio^1
    let w := t/ratio^2
    let B := Reflect.b u/ratio^2
    let e := |m01 v w (Reflect.bRate u t/ratio^3) (Reflect.c u t/ratio^3) B 0|
    e+1/250≤m00 v w (Reflect.cRate u t j/ratio^4) B ∧ e+1/250≤m11 v 0 B 0 := by
  obtain ⟨h,g,l⟩ := Reflect.diagonal u t j
  have i := Reflect.box_potential a b c
  have s : 1/250≤2*Reflect.d u := by
    unfold Reflect.d;linarith only [sq_nonneg (u^2-2/5)]
  dsimp only
  have e : m01 (u/ratio^1) (t/ratio^2) (Reflect.bRate u t/ratio^3)
      (Reflect.c u t/ratio^3) (Reflect.b u/ratio^2) 0=0 := by
    unfold m01 ratio
    linear_combination (27/26)^3*g
  rw [e,abs_zero,zero_add]
  unfold m00 m11 ratio
  constructor
  · ring_nf
    linarith only [h,i]
  · ring_nf
    linarith only [l,s]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.weight_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.scaled_matrix

open Set Filter Metric
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open PhysicalModes GeometricRate MigrationGeometry
variable {k : ℝ} {f : ℝ → ℝ}

/-- The original two pointwise bounds suffice for the full reference
matrix criterion at a smaller scale, including both safety margins. -/
theorem sharpen (h : BoxBound k f) (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (kp : 0<k) :
    Nonempty (Uniform (ratio*k) (fun x => iteratedDeriv 1 f x/(ratio*k))) := by
  let u := ModelField.fromAngle sm per kp 1
  let t := ModelField.fromAngle sm per kp 2
  have e : u.grad=t.val := rfl
  have w (x : ℝ) := scaled_matrix (h.first x) (h.third x) (h.slope_sq sm per kp x)
  refine ⟨⟨rescale u 1,rescale t 2,ModelField.nullField _,rescale (weightB u) 2,
    rescale (weightC u t e) 3,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · funext x
    change iteratedDeriv 1 f x/k^1/ratio^1 = _
    rw [pow_one,pow_one]
    have := ratio_pos
    field_simp
  · exact fun x => scaled (n:=2) (h.second sm per kp x) (by norm_num [ratio])
  · exact fun x => scaled (n:=3) (h.third x) (by norm_num [ratio])
  · exact fun x => scaled (n:=1) (h.first x) (by norm_num [ratio])
  · intro x;change |(0:ℝ)| ≤ 8;norm_num
  · exact fun x => weight_bound (h.first x)
  · exact fun x => (w x).1
  · exact fun x => (w x).2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.sharpen

open Set Filter Metric
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open PhysicalModes GeometricRate MigrationGeometry
variable {k : ℝ} {f : ℝ → ℝ}

theorem slope_product {u t : ℝ} 
    (h : t^2≤27/20*(1-|u|)) : |u*t|≤1/2 := by
  have s : 0 ≤ (3*|u|-2)^2*(3*|u|+1) := by positivity
  have b : u^2*t^2 ≤ |u|^2*(27/20*(1-|u|)) := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg u)
  have c : |u|^2*(27/20*(1-|u|)) ≤ 1/5 := by linarith only [s]
  have x : |u*t|^2≤1/5 := by rw [sq_abs,mul_pow]; exact b.trans c
  nlinarith only [x]

theorem drift (h : MirrorCheck k f) (kp : 0<k) (x : ℝ) :
    |scalarU f x/k^3| ≤ 13 := by
  have z := slope_product (h.toBoxBound.slope_sq h.smooth h.reflect.periodic kp x)
  have wt : |iteratedDeriv 1 f x*iteratedDeriv 2 f x| ≤ 1/2*k^3 := by
    unfold rootJet at z
    rw [div_mul_div_comm,←pow_add,abs_div,abs_of_pos (pow_pos kp _),div_le_iff₀ (pow_pos kp _)] at z
    exact z
  rw [abs_div,abs_of_pos (pow_pos kp 3),div_le_iff₀ (pow_pos kp 3),scalarU,tangentRate]
  apply (abs_sub ..).trans
  linarith only [h.reflect.ramp h.smooth x,h.mass,wt]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.slope_product
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.drift

open Set Filter Metric
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open PhysicalModes GeometricRate MigrationGeometry
variable {k : ℝ} {f : ℝ → ℝ}

private theorem resized {z B C : ℝ} {n : ℕ}
    (kp : 0<k) (u : |z/k^n|≤B) (w : B≤C*(9/10*ratio)^n) :
    |z/(9/10*(ratio*k))^n|≤C := by
  have pp : 0<9/10*(ratio*k) := by have := ratio_pos; positivity
  rw [abs_div,abs_of_pos (pow_pos kp n),div_le_iff₀ (pow_pos kp n)] at u
  rw [abs_div,abs_of_pos (pow_pos pp n),div_le_iff₀ (pow_pos pp n),
    ←mul_assoc (9/10) ratio k,mul_pow,←mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_right w (pow_pos kp _).le)

theorem angle (h : MirrorCheck k f) (kp : 0<k) :
    Panel.BufferedAngle (9/10*(ratio*k)) f := by
  refine ⟨⟨h.smooth,h.reflect.periodic,?_,?_,?_,?_⟩,?_⟩
  · exact fun x => resized (n:=1) kp (h.first x) (by norm_num [ratio])
  · exact fun x => resized (n:=2) kp
      (h.toBoxBound.second h.smooth h.reflect.periodic kp x) (by norm_num [ratio])
  · exact fun x => resized (n:=3) kp (h.third x) (by norm_num [ratio])
  · exact fun x => resized kp (drift h kp x) (by norm_num [ratio])
  · exact fun x => resized (n:=3) kp (h.third x) (by norm_num [ratio])

/-- A single analytic choice of weights improves both the matrix test
and the angle test for every reflected reference satisfying the original bounds. -/
theorem joint (h : MirrorCheck k f) (kp : 0<k) :
    ∃ K : ℝ, 0<K ∧ K^4 < 43/50*k^4 ∧ Panel.BufferedAngle (9/10*K) f ∧
      Nonempty (Uniform K (fun x => iteratedDeriv 1 f x/K)) := by
  exact ⟨ratio*k,mul_pos ratio_pos kp,by rw [mul_pow]; exact mul_lt_mul_of_pos_right gain (pow_pos kp _),angle h kp,sharpen h.toBoxBound h.smooth h.reflect.periodic kp⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.angle
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.joint

open Set Filter Metric
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open PhysicalModes GeometricRate MigrationGeometry
variable {k : ℝ} {f : ℝ → ℝ}

open MigrationGeometry.Reflect
variable {u t j X Y Z : ℝ → ℝ}

def flux (u t X Y : ℝ) := 2*b u*X*Y+c u t*X^2

theorem flux_rate {s : ℝ} (a : HasDerivAt u (t s) s) (h : HasDerivAt t (j s) s)
    (l : HasDerivAt X (Y s) s) (m : HasDerivAt Y (Z s) s) :
    HasDerivAt (fun x => flux (u x) (t x) (X x) (Y x))
      (quadraticRate 0 (b (u s)) (c (u s) (t s)) 0 (bRate (u s) (t s))
        (cRate (u s) (t s) (j s)) (X s) (Y s) (Z s)) s := by
  have i : HasDerivAt (fun x => b (u x)) (bRate (u s) (t s)) s := by
    unfold b d bRate d₁
    apply (((a.pow 2).const_mul (5/4)).add
      (((((a.pow 2).sub_const (2/5)).pow 2).div_const 5).const_add (1/500))).congr_deriv
    norm_num
    ring
  have r : HasDerivAt (fun x => c (u x) (t x)) (cRate (u s) (t s) (j s)) s := by
    unfold c cRate d₁ d₂
    apply ((a.sub ((a.const_mul (4/5)).mul ((a.pow 2).sub_const (2/5)))).mul h).congr_deriv
    norm_num
    ring
  apply (((((i.const_mul 2).mul l).mul m)).add (r.mul (l.pow 2))).congr_deriv
  unfold quadraticRate
  norm_num
  ring

theorem derivative_bound (a : ∀ x,HasDerivAt u (t x) x) (h : ∀ x,HasDerivAt t (j x) x)
    (hu : ∀ x,|u x|≤1) (hj : ∀ x,|j x|≤27/40) (x : ℝ) :
    t x^2 ≤ 27/20*(1-|u x|) := by
  have l : (0:ℝ)<27/40 := by norm_num
  rcases le_total 0 (u x) with e|e
  · have k := landau_upper (k:=1) zero_lt_one l (t:=t) (u:=u) (j:=j)
      (by simpa only [one_mul] using a) (by simpa only [one_mul] using h) (U:=1)
      (fun s => (abs_le.mp (hu s)).2) (fun s => (abs_le.mp (hj s)).1) x
    rw [abs_of_nonneg e]; linarith only [k]
  · have k := landau_upper (k:=1) zero_lt_one l (t:=-t) (u:=-u) (j:=-j)
      (fun s => by simpa only [one_mul,Pi.neg_apply] using (a s).neg)
      (fun s => by simpa only [one_mul,Pi.neg_apply] using (h s).neg)
      (U:=1) (fun s => by rw [Pi.neg_apply];linarith only [(abs_le.mp (hu s)).1])
      (fun s => neg_le_neg (abs_le.mp (hj s)).2) x
    rw [abs_of_nonpos e]
    simp only [Pi.neg_apply,neg_sq] at k
    linarith only [k]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.flux_rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.derivative_bound

open Set Filter Metric
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open PhysicalModes GeometricRate MigrationGeometry
variable {k : ℝ} {f : ℝ → ℝ}

open MigrationGeometry.Reflect NormalJacobi
/-- Global periodic estimate in normalized arclength. Only the curvature
and its second derivative need pointwise bounds. -/
theorem integrated {L : ℝ} (p : 0≤L) {u t j X Y Z : ℝ → ℝ}
    (a : ∀ x,HasDerivAt u (t x) x) (h : ∀ x,HasDerivAt t (j x) x)
    (l : ∀ x,HasDerivAt X (Y x) x) (m : ∀ x,HasDerivAt Y (Z x) x)
    (cj : Continuous j) (cz : Continuous Z)
    (hu : ∀ x,|u x|≤1) (hj : ∀ x,|j x|≤27/40)
    (eu : u L=u 0) (et : t L=t 0) (ex : X L=X 0) (ey : Y L=Y 0) :
    (∫ x in (0:ℝ)..L,reducedForm (u x) (t x) (X x) (Y x) (Z x)) ≤
      ∫ x in (0:ℝ)..L,106747/125000*X x^2 - 1/250*Y x^2 - (Z x+b (u x)*X x)^2 := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (a x).continuousAt
  have ct : Continuous t := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun x => (l x).continuousAt
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun x => (m x).continuousAt
  let g := fun x => 106747/125000*X x^2 - 1/250*Y x^2 - (Z x+b (u x)*X x)^2
  let w := fun x => quadraticRate 0 (b (u x)) (c (u x) (t x)) 0 (bRate (u x) (t x))
    (cRate (u x) (t x) (j x)) (X x) (Y x) (Z x)
  have cg : Continuous g := by unfold g b d;fun_prop
  have cw : Continuous w := by
    unfold w quadraticRate b c bRate cRate d d₁ d₂
    fun_prop
  have cr : Continuous (fun x => reducedForm (u x) (t x) (X x) (Y x) (Z x)) := by
    unfold reducedForm;fun_prop
  have z : (∫ x in (0:ℝ)..L,w x)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => flux_rate (a s) (h s) (l s) (m s)) (cw.intervalIntegrable _ _),
      eu,et,ex,ey,sub_self]
  have i := intervalIntegral.integral_mono (μ:=MeasureTheory.volume) p
    (cr.intervalIntegrable _ _) ((cg.fun_add cw).intervalIntegrable _ _)
    (fun x => improved_rate (hu x) (hj x) (derivative_bound a h hu hj x) (X x) (Y x) (Z x))
  rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _) (cw.intervalIntegrable _ _),
    z,add_zero] at i
  exact i

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive.integrated

open Lean Elab Command in
run_cmd do
  let mut n : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`MigrationGeometry.Reflect).isPrefixOf name ||
        (`MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Adaptive).isPrefixOf name then
      for ax in (← collectAxioms name) do
        unless (#[`propext, `Classical.choice, `Quot.sound] : Array Name).contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      n := n + 1
  unless n > 20 do throwError "Missing results"
  logInfo m!"Checked {n} declarations in the two namespaces."
