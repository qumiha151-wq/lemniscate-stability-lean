import CentroidEscape.ShortChord
import Mathlib.Tactic.Module

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Chord
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Data needed to propagate a finite sample into a bound on all nearby secants. -/
structure Control (F : E → Y) (p : E) (d M : ℝ) : Prop where
  positive : 0 < d
  nonneg : 0 ≤ M
  cont : ContinuousOn F (Metric.closedBall p (2*d))
  mid : ∀ a ∈ Metric.closedBall p (2*d), ∀ b ∈ Metric.closedBall p (2*d),
    ‖F ((1/2:ℝ) • (a+b))-(1/2:ℝ) • (F a+F b)‖ ≤ M*‖a-b‖^2

variable {F : E → Y} {p x v : E} {d M L : ℝ}

theorem shifted (hu : ‖v‖=1) (hx : ‖x-p‖≤d) {s : ℝ} (hs : s ∈ Icc 0 d) :
    x+s • v ∈ Metric.closedBall p (2*d) := by
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_right_comm]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,hu]
  linarith only [hs.2,hx]

theorem line {x v : E} {s t : ℝ} (hv : ‖v‖=1) :
    ‖x+s • v-(x+t • v)‖ = |s-t| := by
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,hv,Real.norm_eq_abs,mul_one]

theorem avgline (x v : E) (s t : ℝ) :
    x+((s+t)/2) • v = (1/2:ℝ) • (x+s • v+(x+t • v)) := by module

variable (c : Control F p d M)
include c

theorem translate (hu : ‖v‖=1) (hx : ‖x-p‖≤d) :
    ‖F (x+d • v)-F x-(F (p+d • v)-F p)‖ ≤ 16*M*d^2 := by
  have hd := c.positive
  have hM := c.nonneg
  have h0 : ‖p-p‖ ≤ d := by simpa using hd.le
  have k : x ∈ Metric.closedBall p (2*d) := by rw [Metric.mem_closedBall,dist_eq_norm];linarith
  have a := c.mid _ (shifted hu hx (right_mem_Icc.mpr hd.le)) p
    (Metric.mem_closedBall_self (by positivity))
  have b := c.mid _ (shifted hu h0 (right_mem_Icc.mpr hd.le)) x k
  have u : ‖x+d • v-p‖≤2*d := by
    rw [add_sub_right_comm]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd,hu]
    linarith
  have w : ‖p+d • v-x‖≤2*d := by
    rw [add_sub_right_comm]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd,hu,norm_sub_rev p x]
    linarith
  rw [show p+d • v+x=x+d • v+p by abel] at b
  let z := F ((1/2:ℝ) • (x+d • v+p))
  let P := (1/2:ℝ) • (F (x+d • v)+F p)
  let Q := (1/2:ℝ) • (F (p+d • v)+F x)
  have s : ‖P-z‖ ≤ M*(2*d)^2 := by
    rw [norm_sub_rev]; exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 2) hM)
  have t : ‖z-Q‖ ≤ M*(2*d)^2 :=
    b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) w 2) hM)
  rw [show F (x+d • v)-F x-(F (p+d • v)-F p) = (2:ℝ) • (P-Q) by unfold P Q; module,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [norm_sub_le_norm_sub_add_norm_sub P z Q,s,t]

theorem propagate (hu : ‖v‖=1) (hx : ‖x-p‖≤d)
    (sample : ‖F (p+d • v)-F p‖≤L*d) {s : ℝ} (hs : s ∈ Icc 0 d) :
    ‖F (x+s • v)-F x‖ ≤ (L+20*M*d)*s := by
  let f := fun t : ℝ => F (x+t • v)
  have hv : ContinuousOn f (Icc 0 d) := c.cont.comp
    (show ContinuousOn (fun t : ℝ => x+t • v) (Icc 0 d) by fun_prop)
    (fun _ h => shifted hu hx h)
  have md : ∀ a ∈ Icc 0 d, ∀ b ∈ Icc 0 d,
      ‖f ((a+b)/2)-(1/2:ℝ) • (f a+f b)‖ ≤ M*(a-b)^2 := by
    intro a ha b hb
    have y := c.mid _ (shifted hu hx ha) _ (shifted hu hx hb)
    rw [line hu,sq_abs,← avgline] at y
    exact y
  have e : ‖f d-f 0‖ ≤ (L+16*M*d)*d := by
    have k := translate c hu hx
    have u := norm_sub_le_norm_sub_add_norm_sub (F (x+d • v)-F x) (F (p+d • v)-F p) 0
    rw [sub_zero,sub_zero] at u
    simp only [f,zero_smul,add_zero]
    linarith only [k,u,sample]
  have w := slope c.positive c.nonneg hv md e hs
  rw [show L+16*M*d+4*M*d=L+20*M*d by ring] at w
  simpa only [f,zero_smul,add_zero] using w

end Chord

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Chord.translate
#print axioms CentroidEscape.Short.Chord.propagate
