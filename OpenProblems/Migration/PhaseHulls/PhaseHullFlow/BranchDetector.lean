import PhaseHullFlow.PhaseTraces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Detecting a branch without dividing by stress at a turning point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

def gate (c u : ℝ) := Real.smoothTransition (2-4*u^2/c)
def side (c p : ℝ) := 2*Real.smoothTransition (2*p/c+1/2)-1
def mark (c u p : ℝ) := gate c u*side c p
def oval (c u p : ℝ) := c≤radius (u^2/2) p

theorem gate_smooth (c : ℝ) : ContDiff ℝ ∞ (gate c) :=
  (Real.smoothTransition.contDiff (n:=⊤)).comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const c))

theorem side_smooth (c : ℝ) : ContDiff ℝ ∞ (side c) :=
  (contDiff_const.mul ((Real.smoothTransition.contDiff (n:=⊤)).comp
    (((contDiff_const.mul contDiff_id).div_const c).add contDiff_const))).sub contDiff_const

theorem gate_off (h : 0<c) (e : c/2<u^2) : gate c =ᶠ[𝓝 u] (fun _ => 0) := by
  filter_upwards [((continuous_id.pow 2).continuousAt (x:=u)).eventually (lt_mem_nhds e)]
    with x i
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos,le_div_iff₀ h]
  change c/2<x^2 at i
  linarith

theorem gate_on (h : 0<c) (e : u^2≤c/4) : gate c u=1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_comm,div_le_iff₀ h]
  linarith

theorem side_top (h : 0<c) (i : c/4<x) : side c x=1 := by
  have a : 1≤2*x/c+1/2 := by rw [←sub_le_iff_le_add,le_div_iff₀ h];linarith
  rw [side,Real.smoothTransition.one_of_one_le a];ring

theorem side_low (h : 0<c) (i : x< -(c/4)) : side c x= -1 := by
  have a : 2*x/c+1/2≤0 := by rw [←le_sub_iff_add_le,div_le_iff₀ h];linarith
  rw [side,Real.smoothTransition.zero_of_nonpos a];ring

theorem oval_cases (h : 0<c) (i : oval c u x) : c/2<u^2 ∨ c/4<x ∨ x< -(c/4) := by
  by_contra! r
  have a := pow_le_pow_left₀ h.le i 2
  rw [Time.radius,Real.sq_sqrt (by positivity)] at a
  nlinarith only [a,sq_pos_of_pos h,mul_nonneg (sub_nonneg.mpr r.2.1)
    (sub_nonneg.mpr r.2.2),pow_le_pow_left₀ (sq_nonneg _) r.1 2]

theorem gate_sign (h : 0<c) (i : oval c u x) :
    mark c u x*x=gate c u*|x| := by
  unfold mark
  rcases oval_cases h i with m|m|m
  · simp [(gate_off h m).eq_of_nhds]
  · rw [side_top h m,abs_of_pos (show 0<x by linarith),mul_one]
  rw [side_low h m,abs_of_neg (show x<0 by linarith)]
  ring

end

/-! ## Differentiating a branch without any derivative of its sign -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

def markU (c u p : ℝ) := deriv (gate c) u*side c p
def markUU (c u p : ℝ) := deriv (deriv (gate c)) u*side c p

theorem branch_chain {G₀ : ℝ → ℝ} (h : 0<c) (r : oval c (f x) (g x))
    (m : HasDerivAt f u x) (j : ContinuousAt g x)
    (b : ∀ t,c/2<t^2 → G₀ =ᶠ[𝓝 t] (fun _ => 0))
    (d : HasDerivAt G₀ y (f x)) :
    HasDerivAt (fun t => G₀ (f t)*side c (g t)) (y*side c (g x)*u) x := by
  rcases oval_cases h r with i|i
  · have p : y=0 := d.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (b _ i))
    rw [p,zero_mul,zero_mul]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [m.continuousAt.eventually (b _ i)] with t v
    rw [show G₀ (f t)=0 from v,zero_mul]
  have v : ∀ᶠ t in 𝓝 x,side c (g t)=side c (g x) := by
    rcases i with i|i
    · filter_upwards [j.eventually (lt_mem_nhds i)] with t y
      rw [side_top h (show c/4<g t from y),side_top h i]
    filter_upwards [j.eventually (gt_mem_nhds i)] with t y
    rw [side_low h (show g t< -(c/4) from y),side_low h i]
  rw [mul_right_comm]
  apply ((d.comp x m).mul_const _).congr_of_eventuallyEq
  filter_upwards [v] with t l
  rw [l];rfl

theorem mark_chain (h : 0<c) (r : oval c (f x) (g x))
    (m : HasDerivAt f u x) (j : ContinuousAt g x) :
    HasDerivAt (fun t => mark c (f t) (g t)) (markU c (f x) (g x)*u) x :=
  branch_chain h r m j (fun _ => gate_off h)
    (((gate_smooth c).differentiable (by simp)) _).hasDerivAt

theorem markU_chain (h : 0<c) (r : oval c (f x) (g x))
    (m : HasDerivAt f u x) (j : ContinuousAt g x) :
    HasDerivAt (fun t => markU c (f t) (g t)) (markUU c (f x) (g x)*u) x := by
  refine branch_chain h r m j ?_
    (((contDiff_infty_iff_deriv.mp (gate_smooth c)).2.differentiable (by simp)) _).hasDerivAt
  intro t k
  exact (gate_off h k).deriv.trans (Eventually.of_forall fun x => deriv_const x (0:ℝ))

end

/-! ## A primitive measuring the part outside the detector -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

def gain (c u : ℝ) := ∫ v in (0:ℝ)..u,gate c v

theorem gain_slope (c u : ℝ) : HasDerivAt (gain c) (gate c u) u := by
  have j := (gate_smooth c).continuous
  exact intervalIntegral.integral_hasDerivAt_right (j.intervalIntegrable _ _)
    (j.stronglyMeasurableAtFilter _ _) j.continuousAt

theorem gain_mono (c : ℝ) : Monotone (gain c) :=
  monotone_of_deriv_nonneg (fun x => (gain_slope c x).differentiableAt)
    (fun x => by rw [(gain_slope c x).deriv];exact Real.smoothTransition.nonneg _)

theorem gain_small (h : 0<c) (j : c≤1) (i : |x|≤c/4) : gain c x=x := by
  have a : (c/4)^2≤c/4 := by nlinarith
  have b : (∫ u in (0:ℝ)..x,gate c u)=(∫ _ in (0:ℝ)..x,(1:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro u w
    have k : u∈Icc (-(c/4)) (c/4) :=
      uIcc_subset_Icc (abs_le.mp (show |(0:ℝ)|≤c/4 by rw [abs_zero];positivity)) (abs_le.mp i) w
    have l := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr k) 2
    rw [sq_abs] at l
    exact gate_on h (l.trans a)
  simpa only [gain,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using b

theorem gain_outside (h : 0<c) (j : c≤1) (i : c/4≤|x|) :
    (c/4)^4≤gain c x*x^3 := by
  have t := show 0<c/4 by positivity
  have y : c/4≤|gain c x| := by
    rcases le_or_gt 0 x with l|l
    · rw [abs_of_nonneg l] at i
      have w := gain_mono c i
      rw [gain_small h j (by rw [abs_of_pos t])] at w
      exact w.trans (le_abs_self _)
    rw [abs_of_neg l] at i
    have o := gain_mono c (show x≤ -(c/4) by linarith)
    rw [gain_small (x:= -(c/4)) h j (by rw [abs_neg,abs_of_pos t])] at o
    linarith only [o,neg_le_abs (gain c x)]
  have a : 0≤gain c x*x^3 := by
    have u : gain c 0=0 := by simp [gain]
    rcases le_total 0 x with l|l
    · exact mul_nonneg (u.symm.trans_le (gain_mono c l)) (pow_nonneg l 3)
    exact mul_nonneg_of_nonpos_of_nonpos ((gain_mono c l).trans_eq u)
      (by exact Odd.pow_nonpos (by decide : Odd 3) l)
  rw [←abs_of_nonneg a,abs_mul,abs_pow,show (c/4)^4=(c/4)*(c/4)^3 by ring]
  exact mul_le_mul y (pow_le_pow_left₀ t.le i 3) (by positivity) (abs_nonneg _)

end

/-! ## A lower bound for the weight up to one spatial derivative -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

def threshold (c : ℝ) := (c/4)^4/2

theorem mark_lower (h : 0<c) (j : c≤1) (i : oval c u x) :
    threshold c ≤ mark c u x*x + gain c u*u^3/2 := by
  rw [gate_sign h i,threshold]
  rcases le_total |u| (c/4) with k|k
  · have v : u^2≤c/4 := by
      have o := pow_le_pow_left₀ (abs_nonneg _) k 2
      rw [sq_abs] at o
      nlinarith
    have p : c/4 ≤ |x| := by
      rcases oval_cases h i with a|a|a
      · linarith
      · exact a.le.trans (le_abs_self _)
      linarith only [a,neg_le_abs x]
    rw [gate_on h v,one_mul,gain_small h j k]
    have z := pow_le_of_le_one (show 0≤c/4 by positivity) (show c/4≤1 by linarith)
      (show (4:ℕ)≠0 by decide)
    nlinarith only [z,p,sq_nonneg (u^2),abs_nonneg x]
  have l : 0≤gate c u := Real.smoothTransition.nonneg _
  linarith only [gain_outside h j k,mul_nonneg l (abs_nonneg x)]

theorem detector_control (h : 0<c) (j : c≤1) (i : oval c u x) (m : |x|≤M) :
    threshold c+gate c u*x^2-gain c u*u^3/2 ≤ (1+M)*(mark c u x*x) := by
  have p := mark_lower h j i
  rw [gate_sign h i] at *
  have l : 0≤gate c u := Real.smoothTransition.nonneg _
  have b := mul_le_mul_of_nonneg_left m (mul_nonneg l (abs_nonneg x))
  rw [mul_assoc,←sq,sq_abs] at b
  linarith only [b,p]

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.oval_cases
#print axioms MigrationGeometry.PhaseHulls.gate_sign
#print axioms MigrationGeometry.PhaseHulls.mark_chain
#print axioms MigrationGeometry.PhaseHulls.markU_chain
#print axioms MigrationGeometry.PhaseHulls.gain_small
#print axioms MigrationGeometry.PhaseHulls.gain_outside
#print axioms MigrationGeometry.PhaseHulls.detector_control
