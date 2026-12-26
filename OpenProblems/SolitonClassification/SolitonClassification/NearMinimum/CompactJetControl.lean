import SolitonClassification.NearMinimum.IndividualBounds

/-! # Compact launch trajectories and smooth stress observations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Metric
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : E → E} {f : ℝ → E} {g h : ℕ → ℝ → E} {d r s : ℕ → ℝ} {T x : ℝ}


theorem path_control (p : Solves V f) (v : ContDiff ℝ 1 V)
    (a : ∀ n, Solves V (g n)) (b : ∀ n, Solves V (h n))
    (i : Tendsto (fun n => g n 0) atTop (𝓝 (f 0)))
    (j : Tendsto (fun n => h n 0) atTop (𝓝 (f 0))) (u : 0≤T) :
    ∃ C, ∀ᶠ n in atTop, ∀ t∈Icc 0 T, dist (g n t) (h n t)≤dist (g n 0) (h n 0)*C := by
  obtain ⟨R,k⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn p.cont.continuousOn
  obtain ⟨L,_,e⟩ := p.tube v u
  obtain ⟨K,m⟩ := v.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:E) (R+1+1)) (isCompact_closedBall _ _)
  have l := ((tendsto_const_nhds (x:=f 0)).dist i).mul_const L
  have z := (i.dist j).mul_const (exp (K*T))
  rw [dist_self,zero_mul] at l z
  refine ⟨exp (K*T),?_⟩
  filter_upwards [l.eventually_lt_const zero_lt_one,z.eventually_lt_const zero_lt_one] with n w y
  refine tube_right m (a n) (b n) ?_ y
  intro t q
  have r := (e _ (a n) w t (by rw [abs_of_nonneg q.1];exact q.2)).trans w.le
  rw [←dist_zero_right]
  apply (dist_triangle _ (f t) _).trans
  rw [dist_zero_right,dist_comm,add_comm]
  exact add_le_add (k _ q) r

end Cubic

end

/-! ## Propagation of a vanishing normalized initial difference on a compact interval -/

section
open Spiral PhaseOrder
namespace Cubic

open Metric
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : E → E} {f : ℝ → E} {g h : ℕ → ℝ → E} {d r s : ℕ → ℝ} {T x : ℝ}


theorem path_vary (p : Solves V f) (v : ContDiff ℝ 1 V)
    (a : ∀ n, Solves V (g n)) (b : ∀ n, Solves V (h n))
    (i : Vary d (fun n => g n 0) (fun n => h n 0) (f 0) 0)
    (l : Tendsto r atTop (𝓝 x)) (u : ∀ᶠ n in atTop, 0≤r n) :
    Vary d (fun n => g n (r n)) (fun n => h n (r n)) (f x) 0 := by
  refine ⟨p.limit v (Eventually.of_forall a) i.left l,p.limit v (Eventually.of_forall b) i.right l,?_⟩
  obtain ⟨C,k⟩ := path_control p v a b i.left i.right (by positivity : 0≤|x|+1)
  have z := i.delta.norm.mul_const C
  rw [norm_zero,zero_mul] at z
  refine squeeze_zero_norm' ?_ z
  filter_upwards [k,l.eventually_lt_const (by linarith only [le_abs_self x] : x< |x|+1),u]
    with n c q w
  rw [norm_smul,norm_smul,←dist_eq_norm,←dist_eq_norm,mul_assoc,dist_comm,dist_comm (h n 0)]
  exact mul_le_mul_of_nonneg_left (c _ ⟨w,q.le⟩) (norm_nonneg _)

end Cubic

end

/-! ## Normalized comparison with the limiting launch on every fixed arclength interval -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

theorem smooth_zero {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p q : ℕ → E} {z : E}
    (w : Vary d p q z 0) {H : E → Z} (h : ContDiffAt ℝ 1 H z) :
    Vary d (fun n => H (p n)) (fun n => H (q n)) (H z) 0 := by
  simpa only [map_zero] using w.along (h.hasStrictFDerivAt (by simp))

structure Companion (d : ℕ → ℝ) (l m : ℕ → Launch) (σ : ℝ) (v : Vector4) : Prop where
  cold : Excess.Signed σ v
  start : Vary d (fun n => (l n).input) (fun n => (m n).input) (0,0,v) 0

namespace Companion
variable (h : Companion d l m σ v)
include h

theorem sub (i : Tendsto φ atTop atTop) :
    Companion (d ∘ φ) (l ∘ φ) (m ∘ φ) σ v := ⟨h.cold,h.start.sub i⟩

theorem same (i : Tendsto r atTop (𝓝 x)) (p : ∀ᶠ n in atTop, 0≤r n) :
    Vary d (fun n => (l n).path (r n)) (fun n => (m n).path (r n)) (0,0,ice v x) 0 := by
  have a : Solves system (fun t => ((0:ℝ),(0:ℝ),ice v t)) := adjoin (travel_d _ _ _)
  refine path_vary a regular (fun n => (l n).path_d) (fun n => (m n).path_d) ?_ i p
  simp only [Launch.path_start,ice,travel_zero]
  exact h.start

theorem jets (i : Tendsto r atTop (𝓝 x)) (p : ∀ᶠ n in atTop, 0≤r n) :
    Vary d (fun n => (l n).curve (r n)) (fun n => (m n).curve (r n)) (ice v x) 0 :=
  smooth_zero (h.same i p) (H:=fun z : Input => z.2.2) (by fun_prop)

end Companion
end Cubic

end

/-! ## Differentiability of the observations on the positive stress locus -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

namespace Smooth
variable (p : 0<mag v)
include p

theorem magnitude : ContDiffAt ℝ 1 mag v := by
  apply ContDiffAt.sqrt (f:=fun z : Vector4 => (z 0^2/2)^2+z 1^2)
  · fun_prop
  exact (mag_sq v).symm ▸ (sq_pos_of_pos p).ne'

theorem radius : ContDiffAt ℝ 1 root v := (magnitude p).sqrt p.ne'

theorem height : ContDiffAt ℝ 1 Frame.shape v :=
  ContDiffAt.div (f:=fun z : Vector4 => z 0) (by fun_prop) (radius p) (positive p).ne'

theorem incline : ContDiffAt ℝ 1 Frame.slope v :=
  ContDiffAt.div (f:=fun z : Vector4 => z 1) (by fun_prop) (magnitude p) p.ne'

theorem longitudinal : ContDiffAt ℝ 1 along v :=
  ContDiffAt.div (f:=rad) (by unfold rad; fun_prop) (magnitude p) p.ne'

theorem transverse : ContDiffAt ℝ 1 across v :=
  ContDiffAt.div (f:=side) (by unfold side; fun_prop) (magnitude p) p.ne'

theorem speed : ContDiffAt ℝ 1 velocity v := by
  have x : ContDiffAt ℝ 1 (fun z : Vector4 => z 2) v := by fun_prop
  have r := radius p
  have c : ContDiffAt ℝ 1 factor v :=
    contDiffAt_const.add (((height p).mul x).div (contDiffAt_const.mul (r.pow 3))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ (positive p).ne')))
  exact (r.mul c).div_const _

end Smooth
end Cubic

end

/-! ## Regularity of the corrected transverse quantity at the limit input -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

theorem Smooth.corrected (p : 0<mag v) :
    ContDiffAt ℝ 1 (fun w : Input => Jc w.1 w.2.2) (x,y,v) := by
  have a := Smooth.height p
  have b := Smooth.incline p
  have c := Smooth.longitudinal p
  have e := Smooth.transverse p
  have i := Smooth.radius p
  have P : ContDiffAt ℝ 1 (fun z => FrozenStress.psi (Frame.shape z) (Frame.slope z)
      (along z) (across z)) v := by
    unfold FrozenStress.psi
    exact (((a.pow 3).mul ((c.pow 2).sub ((e.pow 2).div_const 2))).div_const 6).sub
      ((((a.mul b).mul c).mul e).div_const 2)
  have j : ContDiffAt ℝ 1 (fun z => impact z-FrozenStress.psi (Frame.shape z)
      (Frame.slope z) (along z) (across z)/root z^2) v :=
    (i.mul e).sub (P.div (i.pow 2) (pow_ne_zero _ (positive p).ne'))
  have u : ContDiffAt ℝ 1 (fun w : Input => w.2.2) (x,y,v) := by fun_prop
  have f : ContDiffAt ℝ 1 (fun w : Input => w.1) (x,y,v) := by fun_prop
  exact (j.comp (x,y,v) u).add (f.mul (a.comp (x,y,v) u))

theorem Smooth.first (p : 0<mag v) (σ : ℝ) : ContinuousAt (first σ) v := by
  apply Ray.start_cont.continuousAt.comp
  exact (continuousAt_const.mul (Smooth.height p).continuousAt).div_const _

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.path_control
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.path_vary
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.same
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.jets
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Smooth.speed
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Smooth.incline
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Smooth.longitudinal
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Smooth.transverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Smooth.corrected
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Smooth.first
