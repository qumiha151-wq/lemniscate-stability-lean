import LengthGrowth.Scale.Curvature

/-! Tangential speed differences and transport. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Spatial constraint on the tangential velocity in an arclength lift. -/
structure Gauge (p : Arc V) (L : ℝ) : Prop extends Curve p L where
  vs : ∀ x, HasDerivAt p.v (-p.speed x) x

theorem Flow.gauge [CompleteSpace V] {m : Motion V} {S t : ℝ} (h : Flow m S)
    (ht : t ∈ Ioo 0 S) : Gauge (m.p t) (m.L t) :=
  ⟨h.active ht,h.v_s ht⟩

namespace Arc
variable (p : Arc V)
def transportE (c y : ℝ) := p.flux y + (p.v y-c)*p.e y
def transportT (c y : ℝ) := (p.v y-c) • p.T y - p.F y
def transportR (c y : ℝ) := (p.v y-c) • p.R y
def work (x : ℝ) := ⟪p.Ks x,p.F x⟫
def couple (x : ℝ) := biv (p.F x) (p.T x)
def spin (x : ℝ) := biv (p.K x) (p.F x)
def spin₁ (x : ℝ) := biv (p.Ks x) (p.F x)
def spin₂ (x : ℝ) := p.speed x • p.R x

end Arc

namespace Gauge
variable {p : Arc V} {L : ℝ} (g : Gauge p L)
include g

theorem cv : Continuous p.v := continuous_iff_continuousAt.mpr fun x => (g.vs x).continuousAt
theorem cE (c : ℝ) : Continuous (p.transportE c) :=
  g.cφ.add ((g.cv.sub (continuous_const (y:=c))).mul g.ce)
theorem cT₀ (c : ℝ) : Continuous (p.transportT c) :=
  ((g.cv.sub (continuous_const (y:=c))).smul g.cT).sub g.cF
theorem cR₀ (c : ℝ) : Continuous (p.transportR c) := (g.cv.sub (continuous_const (y:=c))).smul g.cR

theorem weightedE {w : ℝ → ℝ} (cw : Continuous w) (x c : ℝ) :
    avg w (p.transportE c) x =
      avg w (fun y => p.flux y+p.v y*p.e y) x - c * avg w p.e x := by
  have k := avg_smul c w p.e x
  simp only [smul_eq_mul] at k
  rw [← k,← avg_sub (f:=fun y => p.flux y+p.v y*p.e y) cw
    (g.cφ.add (g.cv.mul g.ce)) (g.ce.const_mul c)]
  exact congrArg (fun f => avg w f x) (funext fun y => by unfold Arc.transportE; ring)

theorem weightedT {w : ℝ → ℝ} (cw : Continuous w) (x c : ℝ) :
    avg w (p.transportT c) x = avg w p.Xv x - c • avg w p.T x := by
  have d : Continuous p.Xv := (g.cv.smul g.cT).sub g.cF
  rw [← avg_smul,← avg_sub (g:=fun y => c • p.T y) cw d (continuous_const.smul g.cT)]
  exact congrArg (fun f => avg w f x) (funext fun y => by
    unfold Arc.transportT Arc.Xv; module)

theorem weightedR {w : ℝ → ℝ} (cw : Continuous w) (x c : ℝ) :
    avg w (p.transportR c) x =
      avg w (fun y => p.v y • p.R y) x - c • avg w p.R x := by
  rw [← avg_smul,← avg_sub (f:=fun y => p.v y • p.R y) (g:=fun y => c • p.R y) cw
    (g.cv.smul g.cR) ((continuous_const (y:=c)).smul g.cR)]
  exact congrArg (fun f => avg w f x) (funext fun y => sub_smul _ _ _)

theorem P_eq (x : ℝ) : p.P x = avg ρ (p.transportE (p.v x)) x :=
  (g.weightedE cρ x _).symm
theorem Q_eq (x : ℝ) : p.Q x = avg ρ (p.transportT (p.v x)) x :=
  (g.weightedT cρ x _).symm

theorem cP : Continuous p.P₀ := avg_cont cρ (g.cφ.add (g.cv.mul g.ce))
theorem cQ : Continuous p.Q₀ := avg_cont cρ ((g.cv.smul g.cT).sub g.cF)

end Gauge

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

namespace Gauge
variable {p : Arc V} {L : ℝ} (g : Gauge p L)
include g

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

theorem dv {u : ℝ} (hu : u ∈ band) :
    |p.v (x-u)-p.v x| ≤ 128*p.amp x*p.noise x := by
  have m := p.amp_nn x
  have n := p.noise_nn x
  let C := 128*p.amp x
  have k : 0 ≤ C := by unfold C; positivity
  have y := local_osc (g:=fun s => -p.speed s) g.cSpeed.neg g.vs (x:=x) hu zero_le_one
    (h:=fun z => C^2 * ‖p.F (x-z)‖^2) ((g.cforce x).pow 2 |>.const_mul (C^2))
    (fun _ => by positivity)
    (fun z hz => by
      have q := stripe_mono hz
      have b := g.K_cap a (abs_le.mp (q.trans (stripe hu)) : z ∈ band)
      rw [one_mul,norm_neg,Real.norm_eq_abs,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (dot_bound b le_rfl) 2)
  rw [one_mul,Real.norm_eq_abs,intervalIntegral.integral_const_mul] at y
  apply le_of_sq_le_sq _ (mul_nonneg k n)
  rw [mul_pow,p.noise_sq,vol_one]
  exact y

theorem T_cost {w : ℝ → ℝ} (cw : Continuous w) (hw : BoundedWeight w) :
    ‖avg w (p.transportT (p.v x)) x‖ ≤ 80000*p.amp x*p.noise x := by
  have a1 : ‖avg w (fun y => (p.v y - p.v x) • p.T y) x‖ ≤
      2*(300*(128*p.amp x*p.noise x*1)) := by
    apply avg_sup
    intro u hu
    exact mul_le_mul (hw _ hu) (scalar_bound (g.dv a hu) (g.unit _).le)
      (norm_nonneg _) (by norm_num)
  have a2 : ‖avg w p.F x‖ ≤ 2*300*p.noise x := by
    rw [p.noise_eq]
    exact avg_l2 (g.cforce x) (fun u hu => mul_le_mul_of_nonneg_right
      (hw u hu) (norm_nonneg _)) (by norm_num)
  have e : avg w (p.transportT (p.v x)) x =
      avg w (fun y => (p.v y-p.v x) • p.T y) x - avg w p.F x :=
    avg_sub cw ((g.cv.sub (continuous_const (y:=p.v x))).smul g.cT) g.cF x
  rw [e]
  apply (dif_bound a1 a2).trans
  linarith only [mul_le_mul_of_nonneg_right (p.amp_one x) (p.noise_nn x),p.noise_nn x]

theorem R_cost {w : ℝ → ℝ} (hw : Mild w) :
    ‖avg w (p.transportR (p.v x)) x‖ ≤ 65536*p.amp x*p.noise x := by
  have c := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) (p.amp_nn x)) (p.noise_nn x)
  apply (avg_l2 (g.cweighted x) (c:=128*(128*p.amp x*p.noise x)) _ (by positivity)).trans
  · have k := (p.weight_L x).trans (by linarith only [Curve.root_small a] :
      2*√(p.read x).A ≤ 2)
    linarith only [mul_le_mul_of_nonneg_left k c]
  · intro u hu
    refine (mul_le_mul (hw u hu) (scalar_bound (g.dv a hu)
      (biv_bound (le_refl ‖p.K (x-u)‖) (g.unit (x-u)).le))
      (norm_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)

theorem Q_cost : ‖p.Q x‖ ≤ 80000*p.amp x*p.noise x := by
  rw [g.Q_eq]
  exact g.T_cost a cρ mild0.cap

end Gauge

end

end LengthGrowth.Scale
