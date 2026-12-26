import LengthGrowth.LongChords.PhaseTimeTrace

/-! # Supports for the effective energy and length -/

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
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}

def Sq (P : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 P ∧ IntervalIntegrable (fun s => f s^2) volume 0 P

def pair (P : ℝ) (w f : ℝ → ℝ) := ∫ s in 0..P,w s*f s
def normSq (P : ℝ) (w : ℝ → ℝ) := ∫ s in 0..P,w s^2

theorem AC2.sq (h : AC2 P f) : Sq P (deriv f) := ⟨h.1.intervalIntegrable_deriv,h.2⟩

theorem Sq.of_cont (h : ContinuousOn f (uIcc 0 P)) : Sq P f :=
  ⟨h.intervalIntegrable,(h.pow 2).intervalIntegrable⟩

theorem Sq.prod (x : Sq P f) (y : Sq P g) :
    IntervalIntegrable (fun t => f t*g t) volume 0 P := by
  apply (x.2.add y.2).mono_fun' (x.1.def'.aestronglyMeasurable.mul y.1.def'.aestronglyMeasurable)
  filter_upwards with t
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [sq_nonneg (f t-g t),sq_nonneg (f t+g t),
    sq_nonneg (f t),sq_nonneg (g t)]

theorem Sq.young (p : 0<P) (x : Sq P f) (y : Sq P g) (d : 0<c) :
    2*c* |pair P f g| ≤ c^2*normSq P f+normSq P g := by
  have i := x.prod y
  have u := (x.2.const_mul (c^2)).add y.2
  have v : (∫ s in 0..P,2*c* |f s*g s|) ≤ ∫ s in 0..P,c^2*f s^2+g s^2 := by
    apply intervalIntegral.integral_mono_on p.le (i.abs.const_mul _) u
    intro s _
    rw [abs_mul]
    nlinarith only [sq_nonneg (c* |f s|-|g s|),sq_abs (f s),sq_abs (g s),
      show c^2* |f s|^2=c^2*f s^2 by rw [sq_abs]]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (x.2.const_mul _) y.2,intervalIntegral.integral_const_mul] at v
  apply le_trans _ v
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Real.norm_eq_abs,pair] using intervalIntegral.norm_integral_le_integral_norm
    (μ:=volume) (f:=fun s => f s*g s) p.le

theorem pair_change {w : ℝ → ℝ} (i : Sq P w) (x : Sq P f) (y : Sq P g) :
    pair P w f-pair P w g=pair P w (fun t => f t-g t) := by
  simp only [pair,mul_sub]
  rw [intervalIntegral.integral_sub (i.prod x) (i.prod y)]

end Phase

end

/-! ## Time differences against square-integrable tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}

structure Path (P a b : ℝ) (G : Set ℝ) (N : ℝ → ℝ) (X V : ℝ → ℝ → ℝ) : Prop where
  spatial : ∀ s∈Icc a b, AbsolutelyContinuousOnInterval (X s) 0 P
  loop : ∀ s∈G, X s P=X s 0
  move : ∀ s∈Icc a b,∀ t∈Icc a b,normSq P (fun x => X t x-X s x)≤ |t-s| * |N t-N s|
  speed : ∀ s∈G,Sq P (V s)
  weak : ∀ s∈G,∀ f : ℝ → ℝ, Sq P f → HasDerivAt (fun t => pair P f (X t)) (pair P f (V s)) s

variable (w : Clock a b G D N) (p : 0<P) (path₁ : Path P a b G N X V)
include path₁ p

theorem Path.diff (d : Sq P f) (i : s∈Icc a b) (j : t∈Icc a b) :
    2* |pair P f (X t)-pair P f (X s)| ≤ |t-s| * normSq P f+ |N t-N s| := by
  by_cases h : t=s
  · simp [h]
  have x := (path₁.spatial s i).continuousOn
  have y := (path₁.spatial t j).continuousOn
  have u := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [pair_change d (.of_cont y) (.of_cont x)]
  have v := Sq.young p d (.of_cont (y.sub x)) u
  simp only [Pi.sub_def] at v
  apply le_of_mul_le_mul_left _ u
  linarith only [v,path₁.move s i t j]

include w
theorem Path.observation (d : Sq P f) :
    ContinuousOn (fun t => pair P f (X t)) (Icc a b) := by
  have n : ContinuousOn N (Icc a b) := by
    simpa only [uIcc_of_le w.span.le] using w.ac.continuousOn
  intro s i
  have e : ContinuousWithinAt (fun t => |t-s| * normSq P f+ |N t-N s|) (Icc a b) s :=
    ((continuousWithinAt_id.sub continuousWithinAt_const).abs.mul continuousWithinAt_const).add
      (((n s i).sub continuousWithinAt_const).abs)
  have q := e.tendsto
  simp only [sub_self,abs_zero,zero_mul,zero_add] at q
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ q
  filter_upwards [self_mem_nhdsWithin] with t j
  rw [Real.dist_eq]
  linarith only [path₁.diff p d i j,abs_nonneg (pair P f (X t)-pair P f (X s))]

end Time
end Phase

end

/-! ## Convex supports for inverse speed plus a multiple of length -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Slice
variable (z : Slice P)

def cost (a b : ℝ) := a*z.mass+b*z.size
def grad (a b : ℝ) (f : ℝ → ℝ) := fun t => (a*z.u t^4-b)*f t
def tangent (f : ℝ → ℝ) := fun t => f t/z.u t^2

theorem tangent_cont (h : AC2 P f) : ContinuousOn (z.tangent f) (uIcc 0 P) :=
  h.cont.div (z.au.cont.pow 2) (fun s _ => (sq_pos_of_pos (z.positive s)).ne')

theorem grad_ac (a b : ℝ) (h : AC2 P f) :
    AbsolutelyContinuousOnInterval (z.grad a b f) 0 P :=
  (((ac_pow z.au.1 4).const_mul a).sub
    (LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval).fun_mul h.1

theorem grad_loop (a b : ℝ) (h : f P=f 0) : z.grad a b f P=z.grad a b f 0 := by
  simp only [grad,z.loopU,h]

def penalized (a b : ℝ) (f g : ℝ → ℝ) (s : ℝ) :=
  a*z.u s^2+b*(1/z.u s^2)+f s*z.tangent z.x s+g s*z.tangent z.y s

theorem pen_fin (a b : ℝ) (i : Sq P f) (j : Sq P g) :
    IntervalIntegrable (z.penalized a b f g) volume 0 P := by
  have l := (continuousOn_const (c:=(1:ℝ))).div (z.au.cont.pow 2)
    (fun x _ => (sq_pos_of_pos (z.positive x)).ne')
  exact ((((z.au.cont.pow 2).intervalIntegrable.const_mul a).add
    (l.intervalIntegrable.const_mul b)).add
      (i.prod (.of_cont (z.tangent_cont z.ax)))).add (j.prod (.of_cont (z.tangent_cont z.ay)))

theorem pen_int (a b : ℝ) (i : Sq P f) (j : Sq P g) :
    (∫ s in 0..P,z.penalized a b f g s)=z.cost a b+
      pair P f (z.tangent z.x)+pair P g (z.tangent z.y) := by
  have l := (continuousOn_const (c:=(1:ℝ))).div (z.au.cont.pow 2)
    (fun x _ => (sq_pos_of_pos (z.positive x)).ne')
  have m := (z.au.cont.pow 2).intervalIntegrable (μ:=volume) |>.const_mul a
  have n := l.intervalIntegrable (μ:=volume) |>.const_mul b
  have p := i.prod (.of_cont (z.tangent_cont z.ax))
  have q := j.prod (.of_cont (z.tangent_cont z.ay))
  simp only [Pi.pow_apply,Pi.div_apply] at m n
  unfold penalized cost mass size pair
  rw [intervalIntegral.integral_add ((m.add n).add p) q,intervalIntegral.integral_add
    (m.add n) p,intervalIntegral.integral_add m n,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end Slice
end Phase

end

/-! ## The exact pointwise remainder and its integrated sign -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Slice
variable (z : Slice P)

theorem remainder (w : Slice P) (a b s : ℝ) :
    w.penalized a b (z.grad a b z.x) (z.grad a b z.y) s-
      z.penalized a b (z.grad a b z.x) (z.grad a b z.y) s=
    (a*(w.u s^2-z.u s^2)^2+(b-a*z.u s^4)*(1-(z.x s*w.x s+z.y s*w.y s)))/w.u s^2 := by
  have j := (z.positive s).ne'
  have k := (w.positive s).ne'
  unfold penalized grad tangent
  field_simp
  linear_combination (b-a*z.u s^4)*w.u s^2*z.unit s

theorem support (w : Slice P) (r : 0≤a) (k : ∀ s∈Icc 0 P,a*z.u s^4≤b) :
    z.cost a b+pair P (z.grad a b z.x) (z.tangent z.x)+
      pair P (z.grad a b z.y) (z.tangent z.y) ≤
    w.cost a b+pair P (z.grad a b z.x) (w.tangent w.x)+
      pair P (z.grad a b z.y) (w.tangent w.y) := by
  have i := Sq.of_cont (z.grad_ac a b z.ax).continuousOn
  have j := Sq.of_cont (z.grad_ac a b z.ay).continuousOn
  rw [←z.pen_int a b i j,←w.pen_int a b i j]
  apply intervalIntegral.integral_mono_on z.period.le (z.pen_fin a b i j) (w.pen_fin a b i j)
  intro s h
  rw [←sub_nonneg,z.remainder]
  apply div_nonneg _ (sq_nonneg _)
  apply add_nonneg (mul_nonneg r (sq_nonneg _))
  apply mul_nonneg (sub_nonneg.mpr (k s h))
  linarith only [z.unit s,w.unit s,sq_nonneg (z.x s-w.x s),sq_nonneg (z.y s-w.y s)]

theorem grad_deriv (a b : ℝ) (h : DifferentiableAt ℝ f s)
    (l : DifferentiableAt ℝ z.u s) :
    deriv (z.grad a b f) s=a*deriv (fun t => z.u t^4*f t) s-b*deriv f s := by
  unfold grad
  rw [(((l.hasDerivAt.fun_pow 4).const_mul a).sub_const b |>.fun_mul h.hasDerivAt).deriv,
    ((l.hasDerivAt.fun_pow 4).fun_mul h.hasDerivAt).deriv]
  ring

def rate (a b β : ℝ) := a*(-3*β*z.diss)+b*(3*β*z.expansion)

theorem rate_pair (a b β : ℝ) (i : Sq P (deriv (z.grad a b z.x)))
    (j : Sq P (deriv (z.grad a b z.y))) (m : Sq P (z.velocity β z.x))
    (n : Sq P (z.velocity β z.y)) :
    pair P (deriv (z.grad a b z.x)) (z.velocity β z.x)+
    pair P (deriv (z.grad a b z.y)) (z.velocity β z.y)=z.rate a b β := by
  unfold pair rate diss expansion
  rw [←intervalIntegral.integral_add (i.prod m) (j.prod n),
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((z.bend_fin.const_mul _).const_mul a)
      ((z.grow_fin.const_mul _).const_mul b)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [z.au.1.ae_differentiableAt,z.ax.1.ae_differentiableAt,
    z.ay.1.ae_differentiableAt] with t l h k x
  have e := uIoc_subset_uIcc x
  rw [z.grad_deriv a b (h e) (l e),z.grad_deriv a b (k e) (l e)]
  linear_combination a*z.mass_power (l e) (h e) (k e) β+b*z.size_power (h e) (k e) β

end Slice
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Sq.young
#print axioms LengthGrowth.LongChords.Phase.pair_change
#print axioms LengthGrowth.LongChords.Phase.Time.Path.diff
#print axioms LengthGrowth.LongChords.Phase.Time.Path.observation
#print axioms LengthGrowth.LongChords.Phase.Slice.pen_int
#print axioms LengthGrowth.LongChords.Phase.Slice.remainder
#print axioms LengthGrowth.LongChords.Phase.Slice.support
#print axioms LengthGrowth.LongChords.Phase.Slice.rate_pair
