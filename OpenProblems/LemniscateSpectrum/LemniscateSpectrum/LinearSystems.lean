import LemniscateSpectrum.Multipliers
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique

/-! Linear systems with continuous coefficients and arbitrary continuous parameters. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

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

variable [CompleteSpace E]
variable {D : Type} [TopologicalSpace D] {B : D → ℝ → E →L[ℝ] E} {v : D → E}

omit [CompleteSpace E] in
theorem joint_term (hb : Continuous (Function.uncurry B)) (hv : Continuous v) (n : ℕ) :
    Continuous (fun p : D × ℝ => term (B p.1) (v p.1) n p.2) := by
  induction n with
  | zero => simp only [term]; exact hv.comp continuous_fst
  | succ n ih =>
    simp only [term]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : D × ℝ => fun s => B p.1 s (term (B p.1) (v p.1) n s)) _ continuous_snd
    exact (hb.clm_apply ih).comp ((continuous_fst.fst).prodMk continuous_snd)

theorem continuous_family
    (hb : Continuous (Function.uncurry B)) (hv : Continuous v) :
    Continuous (fun p : D × ℝ => solution (B p.1) (v p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨q,x⟩
  let R := |x|+1
  have pos : 0 < R := by unfold R; positivity
  have bq : Continuous (B q) := hb.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K',k0,k⟩ := coefficient_bound bq R
  let K := K'+1
  let M := ‖v q‖+1
  have k0 : 0 ≤ K := by unfold K;positivity
  let S := {p : D | ‖v p‖ < M ∧ ∀ t ∈ Icc (-R) R, ‖B p t‖ < K}
  have oS : S ∈ 𝓝 q := by
    have a : ∀ᶠ p in 𝓝 q, ‖v p‖ < M :=
      hv.norm.continuousAt.eventually_lt continuousAt_const (by unfold M;linarith)
    apply a.and
    apply isCompact_Icc.eventually_forall_of_forall_eventually (P:=fun p t => ‖B p t‖ < K)
    intro t ht
    exact (hb.norm.continuousAt (x:=(q,t))).eventually_lt continuousAt_const
      (lt_of_le_of_lt (k t (abs_le.mpr ht)) (by unfold K;linarith))
  let U := S ×ˢ Icc (-R) R
  have hU : U ∈ 𝓝 (q,x) :=
    prod_mem_nhds oS (Icc_mem_nhds (by dsimp [R]; linarith [neg_le_abs x])
      (by dsimp [R]; linarith [le_abs_self x]))
  have bound (n : ℕ) (p : D × ℝ) (hp : p ∈ U) :
      ‖term (B p.1) (v p.1) n p.2‖ ≤ M * ((K*R)^n / n.factorial) := by
    have bp : Continuous (B p.1) := hb.comp (continuous_const.prodMk continuous_id)
    have bk : ∀ t, |t| ≤ R → ‖B p.1 t‖ ≤ K :=
      fun t he => (hp.1.2 t (abs_le.mp he)).le
    have hx := abs_le.mpr hp.2
    refine (factorial _ bp bk n hx).trans ?_
    gcongr
    exact hp.1.1.le
  have co : ContinuousOn (fun p : D × ℝ => solution (B p.1) (v p.1) p.2) U :=
    continuousOn_tsum (fun n => (joint_term hb hv n).continuousOn)
      ((Real.summable_pow_div_factorial (K*R)).mul_left M) bound
  exact co.continuousAt hU

end LinearODE

end

end LemniscateSpectrum
