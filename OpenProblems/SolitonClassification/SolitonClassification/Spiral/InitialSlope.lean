import SolitonClassification.Spiral.SlopeComparison

/-! # A unique leading slope for arbitrary positive rotating departures -/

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
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

theorem fourth_fade (L : ℝ) : Tendsto (fun r : ℝ => r^4*fade L r) atTop (𝓝 0) := by
  have t : Tendsto Ray.clock4 atTop atTop :=
    (tendsto_pow_atTop (show (4:ℕ)≠0 by decide)).atTop_div_const (by norm_num)
  have j := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp t).const_mul
    (4*Real.exp (Ray.clock4 L))
  rw [mul_zero] at j
  apply j.congr
  intro r
  simp only [Function.comp_apply,pow_one,fade,Real.exp_sub,Real.exp_neg,Ray.clock4]
  ring

def ratioCap (L : ℝ) := 4*(L^3)^2+1
theorem ratioCap_pos (L : ℝ) : 0 < ratioCap L := by unfold ratioCap; positivity

namespace Far
variable (e : Far z B) (v : 0<B)
include e v

theorem pitch_pos : ∀ᶠ n in atTop, 0 < (z n).b := by
  filter_upwards [e.speed.eventually_const_lt v] with n i
  exact pos_of_mul_pos_left i (sq_nonneg _)

theorem short (r C : ℝ) : ∀ᶠ n in atTop, C*fade r (z n).R ≤ (z n).b := by
  have a := (((fourth_fade r).comp e.large).const_mul C).div_atTop (e.power (i:=2) (by decide))
  filter_upwards [a.eventually_lt_const (_root_.half_pos v),
    e.speed.eventually_const_lt (half_lt_self v)] with n h i
  have p := (z n).pos
  have u : C*((z n).R^4*fade r (z n).R)/(z n).R^2 < (z n).b*(z n).R^2 := h.trans i
  field_simp at u
  exact u.le

theorem ratio : ∀ᶠ n in atTop, (z n).size ≤ (z n).b*ratioCap L := by
  filter_upwards [e.short v L (24*L^2*q),e.pitch_pos v] with n h i
  have p := (z n).slope_decay
  rw [abs_of_pos i] at p
  unfold ratioCap
  linarith only [p,h]

end Far

end

/-! ## A sublinear terminal bound at every fixed arclength scale -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

namespace Far
variable (e : Far z B) (v : 0<B)
include e v

/-- Uniform in the chosen *fixed* radius. The index at which the estimate
holds may depend on that radius. -/
theorem tip (j : L≤r) :
    ∀ᶠ n in atTop, |(z n).x.k (r^3)/(z n).b| ≤ r*(33+5*ratioCap L*K) := by
  filter_upwards [e.short v r (5*q),e.ratio v,e.pitch_pos v,
    e.large.eventually (eventually_ge_atTop r)] with n h i p d
  let w := z n
  have y : r ∈ Icc L w.R := ⟨j,d⟩
  have r₁ := w.box.one.trans j
  have r₀ : 0<r := by linarith only [r₁]
  have u := w.coordinate y (jet w.x r).parts.1
  have a : w.error ≤ w.b*ratioCap L*K :=
    mul_le_mul_of_nonneg_right i w.box.factor.le
  have b : |w.b|=w.b := abs_of_pos p
  have m := mul_le_of_le_one_right w.error0 (Ray.fade_le (by linarith only [w.box.one]) j)
  have l : slow r≤1 := div_le_self zero_le_one (one_le_pow₀ r₁)
  change |w.x.k (r^3)/r|≤w.budget r at u
  rw [Arc.budget,b,abs_div,abs_of_pos r₀,div_le_iff₀ r₀] at u
  change |w.x.k (r^3)/w.b| ≤ _
  rw [abs_div,b,div_le_iff₀ p]
  have j₀ := mul_le_of_le_one_right (show 0≤w.b from p.le) l
  change 5*q*fade r w.R ≤ w.b at h
  linarith only [u,mul_le_mul_of_nonneg_right (m.trans a) r₀.le,
    mul_le_mul_of_nonneg_right h r₀.le,mul_le_mul_of_nonneg_right j₀ r₀.le]

theorem linear_near (u : 0≤T) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ n in atTop, Near (z n).x T ((z n).b*M) := by
  obtain ⟨D,r,i⟩ := estimate u
  let M := ratioCap L*D
  have m := ratioCap_pos L
  refine ⟨M,mul_pos m r,?_⟩
  have l := ((e.speed_zero.mul_const (ratioCap L)).mul_const D)
  rw [zero_mul,zero_mul] at l
  filter_upwards [l.eventually_lt_const zero_lt_one,e.ratio v] with n h j
  unfold M
  rw [←mul_assoc]
  exact i ((le_max_left _ _).trans j) ((le_max_right _ _).trans j) h

end Far

end

/-! ## The selected initial slope has a universal positive leading term -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

theorem large_trial (L C D : ℝ) (p : 0 < ε) :
    ∃ r : ℝ, L≤r ∧ 0<r ∧ r*C+D < ε/2*(r^3) := by
  have h : Tendsto (fun r : ℝ => r^2*(ε/2)) atTop atTop :=
    (tendsto_pow_atTop (show (2:ℕ)≠0 by decide)).atTop_mul_const (_root_.half_pos p)
  obtain ⟨r,i,j,k⟩ := ((eventually_ge_atTop L).and ((eventually_ge_atTop (1:ℝ)).and
    (h.eventually (eventually_gt_atTop (C+|D|))))).exists
  have y : 0<r := zero_lt_one.trans_le j
  refine ⟨r,i,y,?_⟩
  have l := (le_abs_self D).trans (le_mul_of_one_le_left (abs_nonneg D) j)
  linarith only [l,mul_lt_mul_of_pos_left k y]

namespace Far
variable (e : Far z B) (v : 0<B)
include e v

theorem discrepancy (r : ℝ) (i : 0<r) (p : 0<ε) :
    ∀ᶠ n in atTop, ε ≤ |(z n).gapV 0| → ε/2*r^3 ≤ |(z n).gapK (r^3)| := by
  let T := r^3
  have t : 0≤T := by unfold T; positivity
  obtain ⟨M,q,g⟩ := e.linear_near v t
  let d (x : ℝ) := x^2*M^3 + x*M^2
  have a : Continuous (fun x => (d x*T+d x)*T) := by unfold d; fun_prop
  have l := (a.tendsto _).comp e.speed_zero
  rw [show (d 0*T+d 0)*T=0 by simp [d]] at l
  filter_upwards [g,e.pitch_pos v,l.eventually_lt_const (_root_.half_pos p)] with n h b m y
  refine (z n).forced b t h (mul_nonneg b.le q.le) p y ?_
  rw [show (((z n).b*M)^3+((z n).b*M)^2)/(z n).b=d (z n).b by
    unfold d; field_simp]
  exact m

theorem gap_zero : Tendsto (fun n => (z n).gapV 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  obtain ⟨r,i,j,k⟩ := large_trial L (33+5*ratioCap L*K)
    (∫ x in Ioi (0:ℝ), Kernel.moment 0 x) p
  filter_upwards [e.discrepancy v r j p,e.tip v i] with n h l
  rw [Real.dist_eq,sub_zero]
  by_contra! y
  apply k.not_ge
  refine (h y).trans ((abs_sub _ _).trans ?_)
  exact add_le_add l (Kernel.bounded _)

theorem slope_limit :
    Tendsto (fun n => (z n).c/(z n).b) atTop (𝓝 (Kernel.V 0)) := by
  have l := (e.gap_zero v).add_const (Kernel.V 0)
  rw [zero_add] at l
  apply l.congr
  intro n
  rw [Arc.gapV,sub_add_cancel]
  exact congrArg (fun c => c/(z n).b) (initial _ _).2

end Far

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.fourth_fade
#print axioms ClosedSimilarity.Limits.Spiral.Far.short
#print axioms ClosedSimilarity.Limits.Spiral.Far.ratio
#print axioms ClosedSimilarity.Limits.Spiral.Far.tip
#print axioms ClosedSimilarity.Limits.Spiral.Far.linear_near
#print axioms ClosedSimilarity.Limits.Spiral.Far.gap_zero
#print axioms ClosedSimilarity.Limits.Spiral.Far.slope_limit
