import SolitonClassification.Spiral.TransferOffset
import SolitonClassification.Ray.PhaseIdentity

/-! # Real phase lift and clock averaging for the rotating return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (mass density)

namespace Arc
variable (w : Arc L A q K)

def cut := w.slow^2
def phase := Ray.liftPhase w.motion w.cut
def phaseScale (t : ℝ) := w.phase t/w.R^6
def rate (t : ℝ) := w.motion.clock t/w.R^6
def physical (t : ℝ) := Real.sqrt (2*w.motion.w t)/2

theorem cut_pos : 0<w.cut := sq_pos_of_pos w.slow_pos
theorem h : w.motion.h=w.R^6 := rfl
theorem stress_pos (p : 0<w.motion.w t) : 0 < mag (w.zoom (w.fast t)) :=
  pos_of_mul_pos_right (by rw [w.mag_fast];exact p) w.slow_pos.le

theorem initial_jet :
    w.motion.K 0=w.zoom 0 0/w.R^2 ∧ w.motion.J 0=w.zoom 0 1/w.R^4 := by
  have p := w.pos
  simp [motion,time,zoom]
  constructor <;> field_simp

end Arc

structure Clear (w : Arc L A q K) (T : ℝ) : Prop where
  time : 0<T
  k : 0<w.motion.K 0
  j : 0<w.motion.J 0
  bound : ∀ t ∈ Icc (0:ℝ) T, w.cut < w.motion.w t

namespace Clear
variable (g : Clear w T)
include g

theorem pos (i : t ∈ Icc (0:ℝ) T) : 0<w.motion.w t := w.cut_pos.trans (g.bound t i)

theorem initial : 0<w.motion.v 0 :=
  div_pos g.j (g.pos (left_mem_Icc.mpr g.time.le))

theorem identify (i : t ∈ Icc (0:ℝ) T) :
    M (w.phase t) = w.motion.m t ∧ V (w.phase t) = w.motion.v t :=
  Ray.lift_exact _ w.cut_pos g.time g.initial.le g.bound _ i

theorem derivative (i : t ∈ Icc (0:ℝ) T) : HasDerivAt w.phase (w.motion.clock t) t := by
  rw [← Ray.traffic_exact (g.bound t i).le]
  exact Ray.lift_d w.motion w.cut_pos t

theorem dscale (i : t ∈ Icc (0:ℝ) T) : HasDerivAt w.phaseScale (w.rate t) t :=
  (g.derivative i).div_const _

end Clear

end

/-! ## Eventual validity of the phase lift for arbitrary marked arcs -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (mass density)

namespace Far
variable (e : Far z B)
include e

theorem starts_positive :
    ∀ᶠ n in atTop, 0<(z n).motion.K 0 ∧ 0<(z n).motion.J 0 := by
  obtain ⟨p,h,k,_⟩ := e.full_limit
  obtain ⟨a,b,_⟩ := h.triple (t:=0) le_rfl
  have g := tendsto_pi_nhds.mp (k.value 0)
  filter_upwards [(g 0).eventually_const_lt a,(g 1).eventually_const_lt b] with n i j
  have x := (z n).pos
  rw [(z n).initial_jet.1,(z n).initial_jet.2]
  exact ⟨div_pos i (by positivity),div_pos j (by positivity)⟩

theorem clear (u : 0<T) (v : T<endTime) : ∀ᶠ n in atTop, Clear (z n) T := by
  obtain ⟨D,d,h⟩ := e.corridor u v
  have a : Tendsto (fun n => (z n).slow*D) atTop (𝓝 0) := by
    simpa using e.slow_zero.mul_const D
  filter_upwards [e.starts_positive,h,a.eventually_lt_const zero_lt_one] with n k j l
  refine ⟨u,k.1,k.2,?_⟩
  intro t i
  have x := mul_lt_mul_of_pos_left l (z n).slow_pos
  change (z n).slow^2 < ‖(z n).motion.W t‖
  apply lt_of_mul_lt_mul_left _ d.le
  linarith only [x,i.1,j.lower i]
end Far

end

/-! ## The scaled phase rate and the square-root stress density -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (mass density)

theorem Corridor.clock (h : Corridor w D T) (i : t ∈ Icc (0:ℝ) T) :
    |w.rate t-w.physical t| ≤ (2+T)*D/w.R^2 := by
  have a : 0<w.motion.w t := h.positive i
  have p := w.pos
  have l := w.start.force_bound t
  rw [abs_of_nonneg i.1] at l
  have f : |w.motion.m t*w.motion.F t| ≤ 2*(2+T) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w.motion.m_bound a)).trans (by linarith [i.2])
  have d := h.pos
  have u := h.lower i
  have j : 1/w.R^4 ≤ D*w.motion.w t :=
    (show w.slow≤w.slow+t from le_add_of_nonneg_right i.1).trans u
  have v : 1/(D*w.R^4) ≤ w.motion.w t := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at j
    linarith only [j]
  rw [Arc.rate,Arc.physical,Motion.clock,w.h,sub_div,
    show w.R^6*w.motion.r t/2/w.R^6 = √(2*w.motion.w t)/2 by unfold Motion.r; field_simp,
    sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_div,abs_of_pos (by positivity : 0 < w.R^6),
    abs_of_pos (by positivity : 0 < 2*w.motion.w t)]
  apply le_trans (div_le_div_of_nonneg_right
    (div_le_div₀ ((abs_nonneg _).trans f) f (by positivity : 0 < 2*(1/(D*w.R^4)))
      (mul_le_mul_of_nonneg_left v (by norm_num))) (by positivity))
  exact le_of_eq (by field_simp)

theorem Far.physical_at (e : Far z B) (i : t ∈ Icc (0:ℝ) endTime)
    (h : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => (z n).physical (y n)) atTop (𝓝 (density t)) := by
  have a := ((continuous_snd.tendsto _).comp (e.return_pair i h)).norm
  simp only [Function.comp_def] at a
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (Ray.height_nn i)] at a
  exact (a.const_mul 2).sqrt.div_const 2

theorem Far.clock_at (e : Far z B) (i : t ∈ Icc (0:ℝ) T) (u : 0<T) (v : T<endTime)
    (j : ∀ n, y n ∈ Icc (0:ℝ) T) (h : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => (z n).rate (y n)) atTop (𝓝 (density t)) := by
  obtain ⟨D,_,k⟩ := e.corridor u v
  have a : Tendsto (fun n => (z n).rate (y n)-(z n).physical (y n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((e.power (i:=2) (by decide)).const_div_atTop ((2+T)*D))
    filter_upwards [k] with n r
    rw [Real.norm_eq_abs]
    exact r.clock (j n)
  simpa using a.add (e.physical_at ⟨i.1,i.2.trans v.le⟩ h)

end

/-! ## Uniform phase convergence, including the initial layer -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

def angleCap := |BernoulliGeometry.arc (-(π/2))|+|crest|

theorem Arc.phase_start (w : Arc L A q K) : |w.phase 0|≤angleCap := by
  rw [phase,Ray.liftPhase,intervalIntegral.integral_same,add_zero]
  have b := Ray.start_bound (w.motion.K 0/Ray.rootAt w.cut (w.motion.w 0))
  unfold angleCap
  rw [abs_le]
  constructor
  · linarith only [b.1,neg_le_abs (BernoulliGeometry.arc (-(π/2))),abs_nonneg crest]
  · linarith only [b.2,le_abs_self crest,abs_nonneg (BernoulliGeometry.arc (-(π/2)))]

theorem Arc.start_scale (w : Arc L A q K) : |w.phaseScale 0| ≤ angleCap/w.R^6 := by
  have p := w.pos
  rw [phaseScale,abs_div,abs_of_pos (by positivity : 0<w.R^6)]
  exact div_le_div_of_nonneg_right w.phase_start (by positivity)

theorem Clear.close (g : Clear w T) {a : ℝ} (l : 0<a)
    (e : ∀ x ∈ Icc (0:ℝ) T, |w.rate x-density x|<a)
    (i : t ∈ Icc (0:ℝ) T) : |w.phaseScale t-Ray.mass t| ≤ angleCap/w.R^6 + a*T := by
  have j := Ray.travel (f := fun x => w.phaseScale x-Ray.mass x) (C:=a) i.1 (by
    intro x k
    have u : x ∈ Icc (0:ℝ) T := ⟨k.1,k.2.trans i.2⟩
    exact ⟨_,(g.dscale u).sub (Ray.mass_d _),(e x u).le⟩)
  rw [Ray.mass_zero,sub_zero,sub_zero] at j
  linarith only [abs_sub_abs_le_abs_sub (w.phaseScale t-Ray.mass t) (w.phaseScale 0),
    j,w.start_scale,mul_le_mul_of_nonneg_left i.2 l.le]

theorem Far.phase_uniform (e : Far z B) (u : 0<T) (v : T<endTime) :
    TendstoUniformlyOn (fun n => (z n).phaseScale) Ray.mass atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  have b : 0<ε/(2*T) := by positivity
  have m := e.uniform (S:=Icc 0 T) isCompact_Icc
    (fun w t => |w.rate t-density t| < ε/(2*T)) (by
      intro w g x i y j h
      have a := ((g.clock_at i u v j h).sub ((Ray.density_cont.tendsto _).comp h)).abs
      rw [sub_self,abs_zero] at a
      exact a.eventually_lt_const b)
  filter_upwards [m,e.clear u v,((e.power (i:=6) (by decide)).const_div_atTop
    angleCap).eventually_lt_const (_root_.half_pos p)] with n i k l
  intro t ht
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt (k.close b i ht)
  rw [show ε/(2*T)*T=ε/2 by field_simp]
  linarith only [l]

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.initial_jet
#print axioms ClosedSimilarity.Limits.Spiral.Clear.identify
#print axioms ClosedSimilarity.Limits.Spiral.Clear.derivative
#print axioms ClosedSimilarity.Limits.Spiral.Far.clear
#print axioms ClosedSimilarity.Limits.Spiral.Corridor.clock
#print axioms ClosedSimilarity.Limits.Spiral.Far.clock_at
#print axioms ClosedSimilarity.Limits.Spiral.Clear.close
#print axioms ClosedSimilarity.Limits.Spiral.Far.phase_uniform
