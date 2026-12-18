import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases

/-! # The oscillator, Hill comparison and one positive pairing -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

/- The following standalone preliminaries are adapted from LemniscateSpectrum.
They use only real scalar oscillators and linear ODEs. -/

section

/-- The dimensionless signed radius q=k/3 on a monotone half period.
The energy and reflection identities are consequences of the scalar
oscillator. They are included here to isolate the change of coordinates. -/
structure Profile (P : ℝ) where
  pos : 0 < P
  q : ℝ → ℝ
  p : ℝ → ℝ
  dq : ∀ x, HasDerivAt q (p x) x
  dp : ∀ x, HasDerivAt p (-q x ^ 3) x
  energy : ∀ x, 2*p x^2 = 1-q x^4
  start : q 0 = 1
  finish : q P = -1
  decreasing : ∀ x ∈ Ioo (0:ℝ) P, p x < 0
  reflection : ∀ x, q (P-x) = -q x

namespace Profile
variable {P : ℝ} (Q : Profile P)

theorem cq : Continuous Q.q := continuous_iff_continuousAt.mpr fun x => (Q.dq x).continuousAt
theorem cp : Continuous Q.p := continuous_iff_continuousAt.mpr fun x => (Q.dp x).continuousAt

theorem start_p : Q.p 0 = 0 := by
  have e := Q.energy 0
  rw [Q.start] at e
  nlinarith

theorem end_p : Q.p P = 0 := by
  have e := Q.energy P
  rw [Q.finish] at e
  nlinarith

theorem p_reflect (x : ℝ) : Q.p (P-x) = Q.p x := by
  have e := (Q.dq (P-x)).comp x ((hasDerivAt_id' x).const_sub P)
  have f : Q.q ∘ (fun r => P-r) = - Q.q := funext Q.reflection
  rw [f] at e
  have u := e.unique (Q.dq x).neg
  linarith

include Q in
theorem half_pos : 0 < P/2 := _root_.half_pos Q.pos

include Q in
theorem half_lt : P/2 < P := half_lt_self Q.pos

theorem middle : Q.q (P/2) = 0 := by
  have h := Q.reflection (P/2)
  rw [show P-P/2=P/2 by ring] at h
  linarith

theorem falling : StrictAntiOn Q.q (Icc (0:ℝ) P) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) Q.cq.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(Q.dq x).deriv]
  exact Q.decreasing x hx

theorem left_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) (P/2)) : 0 < Q.q x := by
  rw [← Q.middle]
  exact Q.falling ⟨hx.1,(hx.2.trans Q.half_lt).le⟩
    ⟨Q.half_pos.le,Q.half_lt.le⟩ hx.2

end Profile
end

section

open Real
namespace Bernoulli

def pace (t : ℝ) := √((1 + cos t ^ 2)/2)
def stretch (t : ℝ) := (pace t)⁻¹
def arc (t : ℝ) := ∫ s in (0:ℝ)..t, stretch s

theorem pace_pos (t : ℝ) : 0 < pace t := by unfold pace; positivity

theorem pace_sq (t : ℝ) : pace t ^ 2 = (1 + cos t ^ 2)/2 := sq_sqrt (by positivity)

theorem speed (t : ℝ) : 1 ≤ stretch t := by
  have h : pace t ≤ 1 := by nlinarith [pace_sq t,cos_sq_le_one t]
  rw [stretch,← one_div,le_div_iff₀ (pace_pos _),one_mul]
  exact h

theorem continuous_stretch : Continuous stretch := by
  exact (show Continuous pace by unfold pace;fun_prop).inv₀ (fun t => (pace_pos t).ne')

theorem arc_deriv (t : ℝ) : HasDerivAt arc (stretch t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_stretch.intervalIntegrable _ _)
    (continuous_stretch.stronglyMeasurableAtFilter _ _) continuous_stretch.continuousAt

theorem arc_zero : arc 0 = 0 := by simp [arc]

theorem increasing : StrictMono arc := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(arc_deriv t).deriv]; linarith [speed t]

theorem onto : Function.Surjective arc := by
  have d (t : ℝ) : HasDerivAt (fun x => arc x - x) (stretch t - 1) t :=
    (arc_deriv t).sub (hasDerivAt_id' t)
  have h := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    (fun t => by rw [(d t).deriv]; exact sub_nonneg.mpr (speed _))
  have c := continuous_iff_continuousAt.mpr fun t => (arc_deriv t).continuousAt
  intro t
  have a := h (min_le_right t 0)
  have b := h (le_max_right t 0)
  simp only [arc_zero,sub_zero] at a b
  exact intermediate_value_univ (min t 0) (max t 0) c
    (show t ∈ _ from ⟨by linarith [min_le_left t (0:ℝ)],by linarith [le_max_left t (0:ℝ)]⟩)

def phase : ℝ ≃o ℝ := (increasing.orderIsoOfSurjective arc onto).symm

theorem phase_arc (t : ℝ) : phase (arc t) = t := phase.apply_symm_apply t
theorem arc_phase (x : ℝ) : arc (phase x) = x := phase.symm_apply_apply x

theorem phase_deriv (x : ℝ) : HasDerivAt phase (pace (phase x)) x := by
  have d := HasDerivAt.of_local_left_inverse (phase.continuous.continuousAt (x:=x))
    (arc_deriv (phase x)) (by unfold stretch;exact inv_ne_zero (pace_pos _).ne')
    (Eventually.of_forall arc_phase)
  simpa only [stretch,inv_inv] using d

end Bernoulli

end

section

open Real
namespace Bernoulli

def P := arc π

theorem pos : 0 < P := by
  have h := increasing pi_pos
  rw [arc_zero] at h
  exact h

theorem reflect_arc (t : ℝ) : arc (π-t) = P-arc t := by
  have a := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t) stretch π
  have e (u) : stretch (π-u) = stretch u := by simp [stretch,pace,cos_pi_sub]
  simp only [e,sub_zero] at a
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (continuous_stretch.intervalIntegrable 0 (π-t)) (continuous_stretch.intervalIntegrable _ π)
  rw [←a] at h
  exact eq_sub_of_add_eq h

theorem add_arc (t : ℝ) : arc (t+π) = arc t + P := by
  have a := intervalIntegral.integral_comp_add_right (a:=0) (b:=t) stretch π
  have e (u) : stretch (u+π) = stretch u := by simp [stretch,pace,cos_add_pi]
  simp only [e,zero_add] at a
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (continuous_stretch.intervalIntegrable 0 π) (continuous_stretch.intervalIntegrable _ (t+π))
  rw [←a] at h
  rw [add_comm (arc t) P]
  exact h.symm

theorem phase_zero : phase 0 = 0 := by simpa only [arc_zero] using phase_arc 0

theorem phase_end : phase P = π := phase_arc _

theorem reflect (x : ℝ) : phase (P-x) = π - phase x := by
  have h := phase_arc (π-phase x)
  rw [reflect_arc,arc_phase] at h
  exact h

theorem advance (x : ℝ) : phase (x+P) = phase x + π := by
  have h := phase_arc (phase x+π)
  rw [add_arc,arc_phase] at h
  exact h

def q (x : ℝ) := cos (phase x)
def z (x : ℝ) := sin (phase x)
def r (x : ℝ) := pace (phase x)
def p (x : ℝ) := -z x*r x

theorem circle (x : ℝ) : q x^2+z x^2 = 1 := cos_sq_add_sin_sq _
theorem square (x : ℝ) : r x^2 = (1 + q x^2)/2 := pace_sq _

theorem dq (x : ℝ) : HasDerivAt q (p x) x :=
  (hasDerivAt_cos _).comp x (phase_deriv x)

theorem dz (x : ℝ) : HasDerivAt z (q x*r x) x :=
  (hasDerivAt_sin _).comp x (phase_deriv x)

theorem dr (x : ℝ) : HasDerivAt r (-q x*z x/2) x := by
  apply (((((dq x).pow 2).const_add 1).div_const 2).sqrt
    (by change (1+q x^2)/2 ≠ 0; positivity)).congr_deriv
  simp only [Pi.pow_apply,p]
  have h : r x ≠ 0 := (pace_pos _).ne'
  unfold r pace q at *
  field_simp
  ring

end Bernoulli

end

section

open Real
namespace Bernoulli

theorem dp (x : ℝ) : HasDerivAt p (-q x^3) x := by
  apply ((dz x).neg.mul (dr x)).congr_deriv
  simp only [Pi.neg_apply]
  linear_combination -q x * square x + q x / 2 * circle x

theorem energy (x : ℝ) : 2 * p x ^ 2 = 1 - q x ^ 4 := by
  unfold p
  rw [mul_pow,neg_sq,square,show z x^2 = 1-q x^2 by linarith [circle x]]
  ring

theorem decreasing (x : ℝ) (h : x ∈ Ioo (0:ℝ) P) : p x < 0 := by
  have a := phase.strictMono h.1
  have b := phase.strictMono h.2
  rw [phase_zero] at a
  rw [phase_end] at b
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi a b)) (pace_pos _)

/-- A concrete instance obtained from a global inverse, with no unknown parameters. -/
def profile : Profile P where
  pos := pos
  q := q
  p := p
  dq := dq
  dp := dp
  energy := energy
  start := by simp only [q,phase_zero,cos_zero]
  finish := by simp only [q,phase_end,cos_pi]
  decreasing := decreasing
  reflection x := by rw [q,q,reflect,cos_pi_sub]

theorem q_anti (x : ℝ) : q (x+P) = -q x := by rw [q,q,advance,cos_add_pi]
theorem z_anti (x : ℝ) : z (x+P) = -z x := by rw [z,z,advance,sin_add_pi]
theorem r_period (x : ℝ) : r (x+P) = r x := by simp only [r,pace,advance,cos_add_pi,neg_sq]
theorem p_anti (x : ℝ) : p (x+P) = -p x := by rw [p,p,z_anti,r_period,neg_mul]

end Bernoulli
end

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

section

/-! Global solutions of linear systems. The factorial estimate is local in
time and requires no smallness condition on the coefficient matrix. -/
namespace LinearODE
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (A : ℝ → E →L[ℝ] E) (v : E)

def term : ℕ → ℝ → E
  | 0 => fun _ => v
  | n+1 => fun t => ∫ s in (0:ℝ)..t, A s (term n s)

def rate (n : ℕ) (t : ℝ) := A t (term A v n t)

def solution (t : ℝ) : E := ∑' n, term A v n t

variable {A} (ha : Continuous A)
include ha

theorem continuous_term (n : ℕ) : Continuous (term A v n) := by
  induction n with
  | zero => rw [term]; exact continuous_const
  | succ n ih =>
    have k : Continuous (fun s => A s (term A v n s)) := ha.clm_apply ih
    rw [term]
    exact continuous_iff_continuousAt.mpr fun x =>
      (intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable 0 x)
        (k.stronglyMeasurableAtFilter _ _) k.continuousAt).continuousAt

theorem term_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (term A v (n+1)) (rate A v n x) x := by
  have k : Continuous (fun s => A s (term A v n s)) :=
    ha.clm_apply (continuous_term v ha n)
  rw [term]
  exact intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable 0 x)
    (k.stronglyMeasurableAtFilter _ _) k.continuousAt

theorem factorial {R K : ℝ} (bound : ∀ x, |x| ≤ R → ‖A x‖ ≤ K)
    (n : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    ‖term A v n x‖ ≤ ‖v‖ * ((K*|x|)^n / n.factorial) := by
  induction n generalizing x with
  | zero => simp [term]
  | succ n ih =>
    let c := ‖v‖ * K^(n+1) / (n.factorial:ℝ)
    have f : Continuous (fun t => A t (term A v n t)) :=
      ha.clm_apply (continuous_term v ha n)
    have g : Continuous (fun t => c*|t-(0:ℝ)|^n) := by fun_prop
    rw [term]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    have j : ∀ t ∈ uIoc (0:ℝ) x, ‖A t (term A v n t)‖ ≤ c*|t-0|^n := by
      intro t ht
      have te : |t| ≤ R := by
        rw [abs_le] at hx ⊢
        have e := uIoc_subset_uIcc ht
        exact ⟨le_trans (le_min (by linarith) hx.1) e.1,
          le_trans e.2 (max_le (by linarith) hx.2)⟩
      calc ‖A t (term A v n t)‖
          ≤ K * (‖v‖ * ((K*|t|)^n / n.factorial)) :=
            (A t).le_of_opNorm_le_of_le (bound t te) (ih te)
        _ = c*|t-0|^n := by dsimp [c]; rw [sub_zero,mul_pow,pow_succ]; ring
    refine le_trans (setIntegral_mono_on
      (f.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (g.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc j) ?_
    rw [integral_const_mul, integral_pow_abs_sub_uIoc,sub_zero,Nat.factorial_succ]
    unfold c
    push_cast
    rw [mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    exact le_of_eq (by ring)

end LinearODE

end

section

namespace LinearODE
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : ℝ → E →L[ℝ] E} (v : E) (ha : Continuous A)

omit [CompleteSpace E] in
theorem coefficient_bound (ha : Continuous A) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ R → ‖A x‖ ≤ K := by
  obtain ⟨c,b⟩ := isCompact_Icc (a:=-R) (b:=R) |>.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨max c 0,le_max_right _ _,fun x hx => (b x (abs_le.mp hx)).trans (le_max_left _ _)⟩

include ha

theorem summable (x : ℝ) : Summable (fun n => term A v n x) := by
  obtain ⟨K,_,b⟩ := coefficient_bound ha |x|
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial (K*|x|)).mul_left ‖v‖)
    (fun n => factorial v ha b n le_rfl)

theorem initial : solution A v 0 = v := by
  rw [solution, (summable v ha 0).tsum_eq_zero_add]
  simp [term]

theorem evolves (x : ℝ) : HasDerivAt (solution A v) (A x (solution A v x)) x := by
  let R := |x|+1
  obtain ⟨K,k,b⟩ := coefficient_bound ha R
  let u (n : ℕ) := K * (‖v‖ * ((K*R)^n/n.factorial))
  have su : Summable u :=
    ((Real.summable_pow_div_factorial (K*R)).mul_left ‖v‖).mul_left K
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have bound (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-R) R) : ‖rate A v n y‖ ≤ u n := by
    have l := (abs_lt.mpr hy).le
    apply (A y).le_of_opNorm_le_of_le (b y l)
    refine (factorial v ha b n l).trans ?_
    gcongr
  have d := hasDerivAt_tsum_of_isPreconnected (g:=fun n => term A v (n+1))
    (g':=rate A v) su isOpen_Ioo isPreconnected_Ioo (fun n y _ => term_deriv v ha n y)
    bound hx ((summable_nat_add_iff 1).mpr (summable v ha x)) hx
  have e : solution A v = fun y => v + ∑' n, term A v (n+1) y := by
    funext y
    rw [solution,(summable v ha y).tsum_eq_zero_add]
    rfl
  have r : A x (solution A v x) = ∑' n, rate A v n x :=
    (A x).map_tsum (summable v ha x)
  rw [r,e]
  exact d.const_add v

end LinearODE

end

section

open scoped NNReal
namespace LinearODE
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : ℝ → E →L[ℝ] E} {P : ℝ}

theorem unique_within (ha : Continuous A) {f g : ℝ → E}
    (hf : ∀ x ∈ Icc 0 P, HasDerivWithinAt f (A x (f x)) (Icc 0 P) x)
    (hg : ∀ x ∈ Icc 0 P, HasDerivWithinAt g (A x (g x)) (Icc 0 P) x) (e : f 0 = g 0) :
    EqOn f g (Icc 0 P) := by
  obtain ⟨K,hK,b⟩ := coefficient_bound ha P
  let c : NNReal := ⟨K,hK⟩
  have lip (t : ℝ) (ht : t ∈ Ico (0:ℝ) P) : LipschitzOnWith c (A t) (univ : Set E) := by
    have l : ‖A t‖₊ ≤ c := by
      change ‖A t‖ ≤ K
      exact b t (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
    exact ((A t).lipschitz.weaken l).lipschitzOnWith
  have right (x) (hx : x ∈ Ico (0:ℝ) P) : Icc 0 P ∈ 𝓝[Ici x] x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx.2)] with t u v
    exact ⟨hx.1.trans u,v⟩
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun x y => A x y) (s:=fun _ => univ) lip
    (fun x hx => (hf x hx).continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (right x hx)) (fun _ _ => trivial)
    (fun x hx => (hg x hx).continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (right x hx)) (fun _ _ => trivial) e

theorem unique (ha : Continuous A) {f g : ℝ → E}
    (hf : ∀ x ∈ Icc 0 P, HasDerivAt f (A x (f x)) x)
    (hg : ∀ x ∈ Icc 0 P, HasDerivAt g (A x (g x)) x) (e : f 0 = g 0) :
    EqOn f g (Icc 0 P) :=
  unique_within ha (fun x hx => (hf x hx).hasDerivWithinAt)
    (fun x hx => (hg x hx).hasDerivWithinAt) e

end LinearODE
end

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

section

/-- An elementary continuation criterion. Positivity just to the right
of zero can fail only through a zero with nonpositive derivative. -/
theorem stay_positive {f g : ℝ → ℝ} {H : ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    (z : f 0 = 0) (s : 0 < g 0)
    (test : ∀ t ∈ Ioc 0 H, (∀ x ∈ Ioo 0 t, 0 < f x) → f t = 0 → 0 < g t) :
    ∀ x ∈ Ioc (0:ℝ) H, 0 < f x := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have local_inc (t : ℝ) (p : 0 < g t) :
      ∃ a b : ℝ, a<t ∧ t<b ∧ StrictMonoOn f (Icc a b) := by
    obtain ⟨a,b,⟨ha,hb⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (cg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds p))
    refine ⟨a,b,ha,hb,strictMonoOn_of_deriv_pos (convex_Icc _ _) cf.continuousOn ?_⟩
    intro x hx
    rw [interior_Icc] at hx
    rw [(df x).deriv]
    exact k hx
  intro x hx
  by_contra! bad
  obtain ⟨a,b,ha,hb,k⟩ := local_inc 0 s
  have start (t : ℝ) (ht : t ∈ Ioc 0 b) : 0 < f t := by
    rw [← z]
    exact k ⟨ha.le,hb.le⟩ ⟨(ha.trans ht.1).le,ht.2⟩ ht.1
  have bx : b < x := lt_of_not_ge fun h => bad.not_gt (start x ⟨hx.1,h⟩)
  have fb := start b ⟨hb,le_rfl⟩
  have zeros : (Icc b x ∩ f ⁻¹' ({0} : Set ℝ)).Nonempty := by
    obtain ⟨t,h,e⟩ := intermediate_value_Icc' bx.le cf.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f b) from ⟨bad,fb.le⟩)
    exact ⟨t,h,e⟩
  obtain ⟨t,⟨hbt,e⟩,least⟩ := (isCompact_Icc.inter_right
    (isClosed_singleton.preimage cf)).exists_isLeast zeros
  change f t = 0 at e
  have ht : 0 < t := hb.trans_le hbt.1
  have before (y : ℝ) (hy : y ∈ Ioo 0 t) : 0 < f y := by
    rcases le_or_gt y b with k'|k'
    · exact start y ⟨hy.1,k'⟩
    by_contra! h
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc' k'.le cf.continuousOn
      (show (0:ℝ) ∈ Icc (f y) (f b) from ⟨h,fb.le⟩)
    have rt := hr.2.trans_lt hy.2
    exact rt.not_ge (least (show r ∈ Icc b x ∩ f ⁻¹' ({0} : Set ℝ) from
      ⟨⟨hr.1,rt.le.trans hbt.2⟩,er⟩))
  have gt := test t ⟨ht,hbt.2.trans hx.2⟩ before e
  obtain ⟨l,r,hl,hr,u⟩ := local_inc t gt
  obtain ⟨y,hy,yt⟩ := exists_between (max_lt ht hl)
  have fy := before y ⟨(max_lt_iff.mp hy).1,yt⟩
  have lt := u ⟨(max_lt_iff.mp hy).2.le,(yt.trans hr).le⟩ ⟨hl.le,hr.le⟩ yt
  linarith

end

section

/-- The real Hill equation with the potential needed by the third
order factor. The first component is the solution, the second its derivative. -/
structure Wave where
  f : ℝ → ℝ
  y : ℝ → ℝ

namespace Profile
variable {P : ℝ} (Q : Profile P)

def hill (x : ℝ) := -(21/16) * Q.q x ^ 2

structure Solves (F : Wave) : Prop where
  df : ∀ x, HasDerivAt F.f (F.y x) x
  dy : ∀ x, HasDerivAt F.y (Q.hill x * F.f x) x

structure Basis (C S : Wave) : Prop where
  cosine : Q.Solves C
  sine : Q.Solves S
  c0 : C.f 0 = 1
  dc0 : C.y 0 = 0
  s0 : S.f 0 = 0
  ds0 : S.y 0 = 1

def hillMatrix (x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (Q.hill x • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem matrix_cont : Continuous Q.hillMatrix := by
  rw [continuous_clm_apply]
  intro v
  have h := Q.cq
  change Continuous (fun x => (v.2, Q.hill x * v.1))
  unfold hill
  fun_prop

theorem start_wave (a b : ℝ) : ∃ F : Wave, Q.Solves F ∧ F.f 0 = a ∧ F.y 0 = b := by
  let V := LinearODE.solution Q.hillMatrix (a,b)
  have d (x : ℝ) : HasDerivAt V ((V x).2,Q.hill x * (V x).1) x :=
    LinearODE.evolves _ Q.matrix_cont x
  have z : V 0 = (a,b) := LinearODE.initial _ Q.matrix_cont
  refine ⟨⟨fun x => (V x).1,fun x => (V x).2⟩,⟨?_,?_⟩,congrArg Prod.fst z,congrArg Prod.snd z⟩
  · exact fun x => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (d x)
  · exact fun x => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (d x)

theorem basis : ∃ C S, Q.Basis C S := by
  obtain ⟨C,c,a,b⟩ := Q.start_wave 1 0
  obtain ⟨S,s,d,e⟩ := Q.start_wave 0 1
  exact ⟨C,S,c,s,a,b,d,e⟩

variable {Q} {F G : Wave}

theorem Solves.cont (v : Q.Solves F) : Continuous F.f :=
  continuous_iff_continuousAt.mpr fun x => (v.df x).continuousAt

theorem Solves.slope_cont (v : Q.Solves F) : Continuous F.y :=
  continuous_iff_continuousAt.mpr fun x => (v.dy x).continuousAt

theorem Solves.wr (v : Q.Solves F) (w : Q.Solves G) (x : ℝ) :
    F.f x * G.y x - F.y x * G.f x = F.f 0 * G.y 0 - F.y 0 * G.f 0 := by
  let L := fun t => F.f t * G.y t - F.y t * G.f t
  have d (r : ℝ) : HasDerivAt L 0 r := by
    apply (((v.df r).mul (w.dy r)).sub ((v.dy r).mul (w.df r))).congr_deriv
    ring
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => d r) (intervalIntegrable_const (a:=0) (b:=x) (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at k
  exact sub_eq_zero.mp k.symm

theorem Basis.wronskian (b : Q.Basis F G) (x : ℝ) :
    F.f x * G.y x - F.y x * G.f x = 1 := by
  rw [b.cosine.wr b.sine x,b.c0,b.s0,b.dc0,b.ds0]
  ring

theorem Solves.reverse (v : Q.Solves F) :
    Q.Solves ⟨fun x => F.f (P-x),fun x => -F.y (P-x)⟩ := by
  constructor
  · intro x
    apply ((v.df (P-x)).comp x ((hasDerivAt_id' x).const_sub P)).congr_deriv
    simp
  · intro x
    apply ((v.dy (P-x)).neg.comp x ((hasDerivAt_id' x).const_sub P)).congr_deriv
    simp [hill,Q.reflection]

end Profile

end

section

namespace Profile
variable {P : ℝ} {Q : Profile P} {C S : Wave}

namespace Basis

/-- Comparison with -q' uses the oscillator coefficient 3. -/
theorem sine_test (b : Q.Basis C S) {t : ℝ} (ht : t ∈ Ioc 0 (P/2))
    (pos : ∀ x ∈ Ioo 0 t, 0 < S.f x) :
    0 < -Q.p t*S.y t - Q.q t^3*S.f t := by
  let f (x : ℝ) := -Q.p x*S.y x - Q.q x^3*S.f x
  have d (x : ℝ) : HasDerivAt f (-(27/16) * Q.p x * Q.q x^2 * S.f x) x := by
    apply ((((Q.dp x).neg.mul (b.sine.dy x))).sub
      (((Q.dq x).pow 3).mul (b.sine.df x))).congr_deriv
    simp only [Pi.pow_apply, Pi.neg_apply, hill]
    ring
  have k : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have q := Q.left_pos (x:=x) ⟨hx.1.le,hx.2.trans_le ht.2⟩
    have p := Q.decreasing x ⟨hx.1,(hx.2.trans_le ht.2).trans Q.half_lt⟩
    rw [(d x).deriv]
    exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (by norm_num) p)
      (sq_pos_of_pos q)) (pos x hx)
  have l := k (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  simpa only [f,Q.start_p,b.s0,neg_zero,zero_mul,mul_zero,sub_zero] using l

theorem positive_sine (b : Q.Basis C S) :
    ∀ x ∈ Ioc (0:ℝ) (P/2), 0 < S.f x := by
  apply stay_positive b.sine.df b.sine.slope_cont b.s0 (by rw [b.ds0];exact one_pos)
  intro t ht k e
  have p := b.sine_test ht k
  rw [e,mul_zero,sub_zero] at p
  exact pos_of_mul_pos_right p (neg_nonneg.mpr (Q.decreasing t
    ⟨ht.1,ht.2.trans_lt Q.half_lt⟩).le)

theorem positive_slope (b : Q.Basis C S) : 0 < S.y (P/2) := by
  have p := b.sine_test (t:=P/2) ⟨Q.half_pos,le_rfl⟩ fun x hx =>
    b.positive_sine x (Ioo_subset_Ioc_self hx)
  rw [Q.middle,zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul,sub_zero] at p
  exact pos_of_mul_pos_right p (neg_nonneg.mpr (Q.decreasing _ ⟨Q.half_pos,Q.half_lt⟩).le)

theorem ratio (b : Q.Basis C S) : StrictAntiOn (fun x => C.f x / S.f x) (Ioc 0 (P/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (b.cosine.cont.continuousOn.div b.sine.cont.continuousOn fun x hx => (b.positive_sine x hx).ne')
  intro x hx
  have p := b.positive_sine x (interior_subset hx)
  rw [((b.cosine.df x).div (b.sine.df x) p.ne').deriv]
  exact div_neg_of_neg_of_pos (by nlinarith [b.wronskian x]) (sq_pos_of_pos p)

/-- The comparison function q has coefficient 1. -/
theorem negative_cosine (b : Q.Basis C S) : C.f (P/2) < 0 := by
  by_contra! bad
  have u := b.positive_sine _ (right_mem_Ioc.mpr Q.half_pos)
  have e (x : ℝ) (hx : x ∈ Ioo 0 (P/2)) : 0 < C.f x := by
    have r := b.ratio (Ioo_subset_Ioc_self hx) (right_mem_Ioc.mpr Q.half_pos) hx.2
    have v := (lt_div_iff₀ (b.positive_sine x (Ioo_subset_Ioc_self hx))).mp
      ((div_nonneg bad u.le).trans_lt r)
    simpa using v
  let f (x : ℝ) := C.f x * Q.p x - C.y x * Q.q x
  have d (x : ℝ) : HasDerivAt f (5/16 * Q.q x^3 * C.f x) x := by
    apply (((b.cosine.df x).mul (Q.dp x)).sub
      ((b.cosine.dy x).mul (Q.dq x))).congr_deriv
    unfold hill; ring
  have k : StrictMonoOn f (Icc 0 (P/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have a := Q.left_pos (Ioo_subset_Ico_self hx)
    have c := e x hx
    rw [(d x).deriv]
    positivity
  have p := k (left_mem_Icc.mpr Q.half_pos.le)
    (right_mem_Icc.mpr Q.half_pos.le) Q.half_pos
  simp only [f,b.dc0,Q.start_p,Q.middle,mul_zero,zero_mul,sub_zero] at p
  exact (mul_nonpos_of_nonneg_of_nonpos bad
    (Q.decreasing _ ⟨Q.half_pos,Q.half_lt⟩).le).not_gt p

theorem hyperbolic (b : Q.Basis C S) : C.f P = S.y P ∧ C.f P < -1 := by
  have e := b.cosine.wr b.sine.reverse (P/2)
  have f := b.sine.wr b.cosine.reverse (P/2)
  have x := mul_neg_of_neg_of_pos b.negative_cosine b.positive_slope
  simp only [show P-P/2=P/2 by ring,sub_zero,b.c0,b.dc0,b.s0,b.ds0] at e f
  constructor <;> nlinarith [b.wronskian (P/2)]

end Basis
end Profile

end

section

namespace Profile
variable {P : ℝ} {Q : Profile P}

structure Paired (Q : Profile P) where
  F : Wave
  G : Wave
  f : Q.Solves F
  g : Q.Solves G
  m : ℝ
  r : ℝ
  s : ℝ
  nonzero : m ≠ 0
  large : 1 < r^2
  small : s^2 < 1
  inv : r*s = 1
  f₀ : F.f 0 = 1
  g₀ : G.f 0 = 1
  df₀ : F.y 0 = m
  dg₀ : G.y 0 = -m
  f₁ : F.f P = r
  g₁ : G.f P = s
  df₁ : F.y P = r*m
  dg₁ : G.y P = s*(-m)

namespace Basis
variable {C S : Wave}

def slope (C S : Wave) (k : ℝ) : Wave :=
  ⟨fun x => C.f x + k * S.f x, fun x => C.y x + k * S.y x⟩

theorem solves_slope (b : Q.Basis C S) (k : ℝ) : Q.Solves (slope C S k) := by
  constructor
  · exact fun x => (b.cosine.df x).add ((b.sine.df x).const_mul _)
  · intro x
    apply ((b.cosine.dy x).add ((b.sine.dy x).const_mul k)).congr_deriv
    simp only [slope]
    ring

theorem paired (b : Q.Basis C S) : Nonempty (Paired Q) := by
  obtain ⟨eq,neg⟩ := b.hyperbolic
  have cross : C.y P * S.f P = C.f P^2-1 := by nlinarith [b.wronskian P]
  have pos : 0 < C.f P^2-1 := by nlinarith
  have nz : S.f P ≠ 0 := by intro h;rw [h,mul_zero] at cross; linarith
  let d := Real.sqrt (C.f P^2-1)
  let m := -d / S.f P
  let r := C.f P-d
  let s := C.f P+d
  have dp : 0 < d := Real.sqrt_pos.mpr pos
  have d2 : d^2 = C.f P^2-1 := Real.sq_sqrt pos.le
  have mn : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr dp.ne') nz
  have dm : m*S.f P = -d := div_mul_cancel₀ _ nz
  have cy : C.y P = -d*m := by
    apply mul_right_cancel₀ nz
    rw [cross,mul_assoc,dm]
    nlinarith
  have rl : 1 < r^2 := by unfold r; nlinarith
  have inv : r*s = 1 := by unfold r s;nlinarith
  have sl : s^2 < 1 := by
    have k : r^2*s^2 = 1 := by rw [←mul_pow,inv,one_pow]
    nlinarith
  refine ⟨⟨slope C S m,slope C S (-m),b.solves_slope _,b.solves_slope _,
    m,r,s,mn,rl,sl,inv,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp only [slope,b.c0,b.dc0,b.s0,b.ds0,neg_mul,dm,cy,←eq,r,s]; ring

end Basis

theorem paired (Q : Profile P) : Nonempty (Paired Q) := by
  obtain ⟨C,S,h⟩ := Q.basis
  exact h.paired
end Profile

end

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Profile
variable {P : ℝ} {Q : Profile P} {C S : Wave}

namespace Basis

theorem repr (b : Q.Basis C S) {F : Wave} (h : Q.Solves F) (x : ℝ) :
    F.f x = F.f 0 * C.f x + F.y 0 * S.f x ∧
    F.y x = F.f 0 * C.y x + F.y 0 * S.y x := by
  have c := b.cosine.wr h x
  have s := h.wr b.sine x
  rw [b.c0,b.dc0,one_mul,zero_mul,sub_zero] at c
  rw [b.ds0,b.s0,mul_one,mul_zero,sub_zero] at s
  constructor
  · linear_combination - F.f x * b.wronskian x + C.f x * s + S.f x * c
  · linear_combination - F.y x * b.wronskian x + C.y x * s + S.y x * c

theorem positive_slope_all (b : Q.Basis C S) (x : ℝ) (hx : x ∈ Icc 0 (P/2)) :
    0 < S.y x := by
  have a : AntitoneOn S.y (Icc 0 (P/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) b.sine.slope_cont.continuousOn
      (fun t _ => (b.sine.dy t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(b.sine.dy t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      (b.positive_sine t (Ioo_subset_Ioc_self ht)).le
  exact b.positive_slope.trans_le (a hx (right_mem_Icc.mpr Q.half_pos.le) hx.2)

/-- On the first quadrant the slope ratio is strictly decreasing too. -/
theorem slope_ratio (b : Q.Basis C S) :
    StrictAntiOn (fun x => C.y x / S.y x) (Icc 0 (P/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (b.cosine.slope_cont.continuousOn.div b.sine.slope_cont.continuousOn
      fun x hx => (b.positive_slope_all x hx).ne')
  intro x hx
  have p := b.positive_slope_all x (interior_subset hx)
  rw [interior_Icc] at hx
  rw [((b.cosine.dy x).div (b.sine.dy x) p.ne').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos p)
  have h : Q.hill x < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (Q.left_pos (Ioo_subset_Ico_self hx)))
  apply lt_of_eq_of_lt _ h
  linear_combination Q.hill x * b.wronskian x

end Basis

/-- Derivative of the product of two real solutions. -/
def cross (F G : Wave) (x : ℝ) := F.y x * G.f x + F.f x * G.y x
def load (Q : Profile P) (F G : Wave) (x : ℝ) := Q.q x * Q.p x * cross F G x
def drift (Q : Profile P) (F G : Wave) := ∫ x in (0:ℝ)..P, Q.load F G x

theorem load_cont {F G : Wave} (f : Q.Solves F) (g : Q.Solves G) :
    Continuous (Q.load F G) :=
  (Q.cq.mul Q.cp).mul ((f.slope_cont.mul g.cont).add (f.cont.mul g.slope_cont))

namespace Paired
variable (D : Q.Paired)

theorem reflected (x : ℝ) :
    D.F.f (P-x) = D.r * D.G.f x ∧ D.F.y (P-x) = -D.r * D.G.y x ∧
    D.G.f (P-x) = D.s * D.F.f x ∧ D.G.y (P-x) = -D.s * D.F.y x := by
  obtain ⟨C,S,b⟩ := Q.basis
  have h := b.repr D.f.reverse x
  have k := b.repr D.g.reverse x
  have a := b.repr D.f x
  have c := b.repr D.g x
  simp only [sub_zero,D.f₁,D.g₁,D.df₁,D.dg₁,D.f₀,D.g₀,D.df₀,D.dg₀] at h k a c
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.1,c.1]; ring
  · rw [neg_eq_iff_eq_neg.mp h.2,c.2]; ring
  · rw [k.1,a.1]; ring
  · rw [neg_eq_iff_eq_neg.mp k.2,a.2]; ring

theorem cross_reflect (x : ℝ) : cross D.F D.G (P-x) = -cross D.F D.G x := by
  obtain ⟨a,b,c,d⟩ := D.reflected x
  unfold cross
  rw [a,b,c,d]
  linear_combination -(D.F.y x * D.G.f x + D.F.f x * D.G.y x) * D.inv

theorem cross_zero : cross D.F D.G (P/2) = 0 := by
  have e := D.cross_reflect (P/2)
  rw [show P-P/2=P/2 by ring] at e
  linarith

theorem cross_formula (b : Q.Basis C S) (x : ℝ) :
    cross D.F D.G x = 2 * (C.f x * C.y x - D.m^2 * (S.f x * S.y x)) := by
  have h := b.repr D.f x
  have k := b.repr D.g x
  unfold cross
  rw [h.1,h.2,k.1,k.2,D.f₀,D.g₀,D.df₀,D.dg₀]
  ring

theorem cross_negative {x : ℝ} (hx : x ∈ Ioo 0 (P/2)) :
    cross D.F D.G x < 0 := by
  obtain ⟨C,S,b⟩ := Q.basis
  let H := P/2
  let A (t : ℝ) := C.f t / S.f t
  let B (t : ℝ) := C.y t / S.y t
  have form (t : ℝ) (ht : t ∈ Ioc 0 (P/2)) :
      cross D.F D.G t = 2 * (S.f t * S.y t) * (A t * B t - D.m^2) := by
    have u := (b.positive_sine t ht).ne'
    have v := (b.positive_slope_all t (Ioc_subset_Icc_self ht)).ne'
    rw [D.cross_formula b]
    unfold A B
    field_simp
  have ht : H ∈ Ioc (0:ℝ) (P/2) := right_mem_Ioc.mpr Q.half_pos
  have h : A H * B H = D.m^2 := by
    have k : 2 * (S.f H * S.y H) ≠ 0 :=
      (mul_pos (by norm_num) (mul_pos (b.positive_sine H ht) b.positive_slope)).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((form H ht).symm.trans D.cross_zero)).resolve_left k)
  have s := Ioo_subset_Ioc_self hx
  have t := Ioo_subset_Icc_self hx
  have a : A H < A x := b.ratio s ht hx.2
  have c : B H < B x := b.slope_ratio t (Ioc_subset_Icc_self ht) hx.2
  have k : B x < 0 := by
    have r := b.slope_ratio (left_mem_Icc.mpr Q.half_pos.le) t hx.1
    simpa only [b.dc0,zero_div,B] using r
  have n : A H < 0 := div_neg_of_neg_of_pos b.negative_cosine (b.positive_sine _ ht)
  have less : A x * B x < D.m^2 := by
    rw [←h]
    exact (mul_lt_mul_of_neg_right a k).trans (mul_lt_mul_of_neg_left c n)
  rw [form x s]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num)
    (mul_pos (b.positive_sine _ s) (b.positive_slope_all _ t))) (sub_neg.mpr less)

end Paired
end Profile

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Profile.Paired
variable {P : ℝ} {Q : Profile P} (D : Q.Paired)

theorem load_reflect (x : ℝ) : Q.load D.F D.G (P-x) = Q.load D.F D.G x := by
  unfold load
  rw [Q.reflection,Q.p_reflect,D.cross_reflect]
  ring

theorem load_first {x : ℝ} (hx : x ∈ Ioo 0 (P/2)) : 0 < Q.load D.F D.G x :=
  mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (Q.left_pos (Ioo_subset_Ico_self hx))
      (Q.decreasing x ⟨hx.1,hx.2.trans Q.half_lt⟩)) (D.cross_negative hx)

theorem load_nonnegative {x : ℝ} (hx : x ∈ Icc 0 P) : 0 ≤ Q.load D.F D.G x := by
  rcases hx.1.eq_or_lt with e|p
  · simp [load,←e,Q.start_p]
  rcases hx.2.eq_or_lt with e|r
  · simp [load,e,Q.end_p]
  rcases lt_trichotomy x (P/2) with h|h|h
  · exact (D.load_first ⟨p,h⟩).le
  · simp [load,h,Q.middle]
  · rw [←D.load_reflect x]
    exact (D.load_first (x:=P-x) ⟨by linarith,by linarith⟩).le

/-- One strictly positive integral measures both pitch obstruction and twist. -/
theorem drift_pos : 0 < Q.drift D.F D.G := by
  have h := Q.pos
  exact intervalIntegral.integral_pos
    h (load_cont D.f D.g).continuousOn (fun _ hx => D.load_nonnegative (Ioc_subset_Icc_self hx))
    ⟨P/4, ⟨by linarith,by linarith⟩, D.load_first ⟨by linarith,by linarith⟩⟩

theorem sum_gap : 2 < D.r^2 + D.s^2 := by
  have a := D.large
  have b := D.small
  have c := D.inv
  have e : D.r ≠ D.s := by intro t; rw [t] at a; linarith
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e)]

end Profile.Paired

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Bernoulli.energy
#print axioms ClosedSimilarity.HillReturn.LinearODE.evolves
#print axioms ClosedSimilarity.HillReturn.Profile.paired
#print axioms ClosedSimilarity.HillReturn.Profile.Paired.cross_negative
#print axioms ClosedSimilarity.HillReturn.Profile.Paired.drift_pos
#print axioms ClosedSimilarity.HillReturn.Profile.Paired.sum_gap
