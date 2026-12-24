import SolitonClassification.Spiral.ShootingDeparture

/-! # Sharp control of the initial slope and the accumulated turning -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)

structure Arc (L A q K : ℝ) where
  b : ℝ
  c : ℝ
  R : ℝ
  box : Box L A q K
  pitch : |b| ≤ A
  slope : |c| ≤ A
  mark : Mark (launch b c) L R q

namespace Arc
variable (w : Arc L A q K)

abbrev x := launch w.b w.c
def size := max |w.b| |w.c|
def error := w.size*K

theorem strip : Strip w.x L w.R q := w.mark.toStrip
theorem order : L ≤ w.R := w.strip.order
theorem pos : 0 < w.R := lt_of_lt_of_le (by linarith only [w.box.one]) w.order
theorem rn : 1 ≤ w.R := w.box.one.trans w.order
theorem size0 : 0≤w.size := (abs_nonneg _).trans (le_max_left _ _)
theorem error0 : 0≤w.error := mul_nonneg w.size0 w.box.factor.le
theorem near : Near w.x (L^3) w.error :=
  w.box.close (le_max_left _ _) (le_max_right _ _) (max_le w.pitch w.slope)
theorem entry : (jet w.x L).W ≤ 10*w.error^2 := enter_W w.box.one w.near

theorem slope_decay :
    w.size ≤ 4*|w.b| *(L^3)^2 + 24*L^2*q*fade L w.R := by
  have l := w.box.one
  have j := w.box.height
  have u := fade_pos L w.R
  have y : |w.b| ≤ 4*|w.b| *(L^3)^2 := by
    linarith only [le_mul_of_one_le_right (abs_nonneg w.b) (one_le_pow₀ (n:=2) w.box.S),
      abs_nonneg w.b]
  have g : 0≤24*L^2*q*fade L w.R := by positivity
  refine max_le (y.trans (le_add_of_nonneg_right g)) ?_
  by_cases e : |w.c| ≤ 4*|w.b| *(L^3)^2
  · exact e.trans (le_add_of_nonneg_right g)
  have n : 0 < |w.c| := lt_of_le_of_lt (by positivity) (lt_of_not_ge e)
  obtain ⟨σ,h,k⟩ : ∃ σ : ℝ, |σ|=1 ∧ σ*w.c=|w.c| := by
    rcases le_total 0 w.c with a|a
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg a,one_mul]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos a,neg_one_mul]⟩
  have v := (w.box.ahead_pos (b:=w.b) h k n w.slope (by linarith only [e])).2
  have z := w.strip.P_at (left_mem_Icc.mpr w.order)
  change floor L |w.c|/2 ≤ ahead (jet w.x L) w.b (slow L) at v
  unfold ahead floor at v
  have a : (|w.c|/(4*L^2))^2 ≤ (6*q*fade L w.R)^2 := by linarith only [v,z]
  have f : |w.c|/(4*L^2) ≤ 6*q*fade L w.R := le_of_sq_le_sq a (by positivity)
  rw [div_le_iff₀ (by positivity)] at f
  linarith only [y,abs_nonneg w.b,f]

end Arc

end

/-! ## A scalar bound simultaneously for the three cyclic variables -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)
namespace Arc
variable (w : Arc L A q K)

def budget (t : ℝ) :=
  5*q*fade t w.R + 5*w.error*fade L t + 32*|w.b| * slow t

theorem coordinate {v : ℝ} (i : r ∈ Icc L w.R) (z : v^2≤(jet w.x r).E) :
    |v| ≤ w.budget r := by
  have a := w.box.height
  have e := w.error0
  have j := fade_pos r w.R
  have k := fade_pos L r
  have h : 0<r := by linarith only [w.box.one,i.1]
  have l : 0≤slow r := by unfold slow; positivity
  have y := z.trans (w.strip.energy i)
  have u := mul_le_mul_of_nonneg_right w.entry (sq_nonneg (fade L r))
  have g (a b c : ℝ) (p : 0≤a) (d : 0≤b) (f : 0≤c) :
      a^2+b^2+c^2 ≤ (a+b+c)^2 := by
    linarith only [mul_nonneg p d,mul_nonneg p f,mul_nonneg d f]
  unfold budget
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans ?_ (g _ _ _ (by positivity) (by positivity) (by positivity))
  rw [sq_abs,mul_pow (32*_) _,mul_pow 32 _,sq_abs]
  linarith only [y,u,sq_nonneg (q*fade r w.R),sq_nonneg (w.error*fade L r)]

def margin (t : ℝ) :=
  15*q*fade t w.R - 15*w.error*fade L t + 96*|w.b| * Real.log t

theorem margin_d (p : 0<r) :
    HasDerivAt w.margin (rate r*w.budget r) r := by
  apply ((((Ray.fade_left r w.R).const_mul (15*q)).sub
    ((Ray.fade_right L r).const_mul (15*w.error))).add
      ((Real.hasDerivAt_log p.ne').const_mul (96*|w.b|))).congr_deriv
  unfold rate budget slow
  field_simp
  ring

theorem margin_bound (r : ℝ) :
    w.margin r-w.margin L ≤ 15*q*fade r w.R+15*w.error+96*|w.b| * Real.log r := by
  unfold margin
  rw [Ray.fade_self]
  linarith only [mul_pos w.box.height (fade_pos L w.R),mul_nonneg w.error0 (fade_pos L r).le,
    mul_nonneg (abs_nonneg w.b) (Real.log_nonneg w.box.one)]

end Arc

end

/-! ## Control up to each radius, including the initial neighborhood of the center -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)
namespace Arc
variable (w : Arc L A q K)

def loss (t : ℝ) := w.error*(L^3+15) + 96*|w.b| *Real.log t
def bound (t : ℝ) := w.loss t + 15*q*fade t w.R

theorem initial_bound (i : L≤r) : w.error*L^3 ≤ w.bound r := by
  unfold bound loss
  linarith only [w.error0,mul_nonneg (abs_nonneg w.b) (Real.log_nonneg (w.box.one.trans i)),
    mul_pos w.box.height (fade_pos r w.R)]

theorem bound_mono (l : L≤s) (e : s≤r) : w.bound s ≤ w.bound r := by
  have p := lt_of_lt_of_le zero_lt_one (w.box.one.trans l)
  have k := mul_le_mul_of_nonneg_left (Real.log_le_log p e) (abs_nonneg w.b)
  have h : fade s w.R ≤ fade r w.R := Real.exp_le_exp.mpr
    (sub_le_sub (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ p.le e 4) (by norm_num : (0:ℝ)≤4)) le_rfl)
  unfold bound loss
  linarith only [k,mul_le_mul_of_nonneg_left h w.box.height.le]

theorem sweep (i : r ∈ Icc L w.R) {f : ℝ → ℝ} (j : |f (L^3)|≤w.error*L^3)
    (d : ∀ t ∈ Icc L r, ∃ v, HasDerivAt f v (t^3) ∧ |v| ≤ |w.x.k (t^3)|) :
    |f (r^3)| ≤ w.bound r := by
  have u := Ray.envelope_diff (f := fun t => f (t^3)) (g := w.margin) i.1 (by
    intro t g
    have a : 0<t := by linarith only [w.box.one,g.1]
    have z := w.coordinate (show t ∈ Icc L w.R from ⟨g.1,g.2.trans i.2⟩)
      (jet w.x t).parts.1
    change |w.x.k (t^3)/t| ≤ _ at z
    rw [abs_div,abs_of_pos a,div_le_iff₀ a] at z
    obtain ⟨v,k,h⟩ := d t g
    have z₁ : HasDerivAt (fun t : ℝ => t^3) (3*t^2) t := by
      simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 3
    refine ⟨_,_,k.comp (h := fun s : ℝ => s^3) t z₁,w.margin_d a,?_⟩
    simp only [abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (show 0<t^2 by positivity),rate]
    linarith only [mul_le_mul_of_nonneg_left (h.trans z) (sq_nonneg t)])
  unfold bound loss
  linarith only [j,u,w.margin_bound r,abs_sub_abs_le_abs_sub (f (r^3)) (f (L^3))]

theorem angle_early (i : s ∈ Icc (0:ℝ) (L^3)) :
    |angle w.x s| ≤ w.error*L^3 := by
  have e := Ray.envelope_diff (f := angle w.x) (g := fun t => w.error*t) i.1 (by
    intro t h
    refine ⟨_,_,angle_d _ _,(hasDerivAt_id' t).const_mul _,?_⟩
    simpa only [mul_one] using w.near.k t ⟨h.1,h.2.trans i.2⟩)
  simp only [angle_zero,sub_zero,mul_zero] at e
  exact e.trans (mul_le_mul_of_nonneg_left i.2 w.error0)

theorem turn (i : r ∈ Icc L w.R) : |angle w.x (r^3)| ≤ w.bound r :=
  w.sweep i (w.angle_early ⟨zero_le_one.trans w.box.S,le_rfl⟩)
    (fun _ _ => ⟨_,angle_d _ _,le_rfl⟩)

theorem angle_bound (i : r ∈ Icc L w.R) (j : s ∈ Icc (0:ℝ) (r^3)) :
    |angle w.x s| ≤ w.bound r := by
  rcases le_total s (L^3) with h|h
  · exact (w.angle_early ⟨j.1,h⟩).trans (w.initial_bound i.1)
  obtain ⟨t,k,rfl⟩ := intermediate_value_Icc i.1
    (show ContinuousOn (fun t : ℝ => t^3) (Icc L r) by fun_prop) ⟨h,j.2⟩
  exact (w.turn ⟨k.1,k.2.trans i.2⟩).trans (w.bound_mono k.1 k.2)
end Arc

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.slope_decay
#print axioms ClosedSimilarity.Limits.Spiral.Arc.coordinate
#print axioms ClosedSimilarity.Limits.Spiral.Arc.margin_d
#print axioms ClosedSimilarity.Limits.Spiral.Arc.sweep
#print axioms ClosedSimilarity.Limits.Spiral.Arc.angle_bound
