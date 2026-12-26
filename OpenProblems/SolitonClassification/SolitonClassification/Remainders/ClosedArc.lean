import SolitonClassification.Remainders.QuarterMoments
import SolitonClassification.Limits.MinimumPeriod
import SolitonClassification.Excess.PeakCuts

/-! # An arc inside one closed period and the finite length bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}

open BernoulliGeometry

theorem one_lap_margin : π/omega0-2*D<minLength := by
  have k : cycle≤2*π := by
    have i (x : ℝ) : speed x≤1 := by
      rw [speed,inv_le_one₀ (root_pos x)]
      nlinarith only [root_pos x,root_sq x,sq_nonneg (cos x)]
    have a := intervalIntegral.integral_mono_on («μ»:=volume)
      (show (0:ℝ)≤2*π by positivity) (speed_continuous.intervalIntegrable _ _)
      (intervalIntegrable_const (c:=(1:ℝ))) (fun x _ => i x)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at a
    exact a
  have u : 3/10<γ := by
    rw [γ,lt_div_iff₀ (sq_pos_of_pos cycle_pos)]
    linarith only [pow_le_pow_left₀ cycle_pos.le k 2,mul_lt_mul_of_pos_right pi_lt_d2 pi_pos,
      pi_pos]
  rw [minLength,←cross_duration,halfTime,←mul_one_div π]
  linarith only [mul_lt_mul_of_pos_right (show π<2+4*γ by linarith only [pi_lt_d2,u]) (show 0<1/omega0 from half_pos)]

theorem spin_bound (p : Profile) : |p.b|≤(Decay.K+1)*μ p := by
  have h := (Decay.pitch_decay p.c p.a p.b 0 0 p.law' p.varies).2.2.2.2.1 p.o
  change (|p.b|/p.a)^6*p.H^2≤Decay.K*p.a at h
  have t := h.trans (mul_le_of_le_one_right Decay.K_pos.le p.a_le)
  have r := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (le_div_self (abs_nonneg p.b) p.ap p.a_le) 6)
    (sq_nonneg p.H)
  have e : (|p.b| *raise p)^6≤Decay.K := by
    rw [mul_pow,show raise p^6=(raise p^3)^2 by ring,raise_cube,p.A_sq]
    exact r.trans t
  have b : |p.b| *raise p≤Decay.K+1 := by
    by_contra! m
    have j : 1≤|p.b| *raise p := by linarith only [m,Decay.K_pos]
    linarith only [pow_le_pow_right₀ j (by decide : 1≤(6:ℕ)),e,m]
  rwa [Excess.mesh,←div_eq_mul_inv,le_div_iff₀ (raise_pos p)]

theorem uniform_budget :
    ∀ᶠ C in atTop, ∀ᶠ H in atTop, ∀ p : Profile, H≤p.H → Budget p C := by
  obtain ⟨M,g⟩ := accuracy
  obtain ⟨N,h⟩ := correctors
  filter_upwards [eventually_ge_atTop placeBound,eventually_ge_atTop (M*(√2*omega0)),
    eventually_ge_atTop forceBound,eventually_ge_atTop (N*(√2*omega0)),
    eventually_ge_atTop (2*(Decay.K+1)*placeBound)] with C i j k l m
  have u : ∃ H, ∀ p : Profile, H≤p.H → 100*C*μ p<1 := by
    apply by_large_sequence
    intro P a b
    have t : Tendsto (fun n => (P n).A) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp a
    have v : Tendsto (fun n => 100*C*μ (P n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (mesh_limit t).const_mul (100*C)
    obtain ⟨n,e⟩ := (v.eventually (gt_mem_nhds zero_lt_one)).exists
    exact b n e
  obtain ⟨H,v⟩ := u
  filter_upwards [eventually_ge_atTop H] with L f
  intro p e
  refine ⟨⟨⟨M,g,j⟩,i,?_,v _ (f.trans e)⟩,k,⟨N,h,l⟩⟩
  linarith only [mul_le_mul_of_nonneg_right m (Excess.mesh_pos p).le,
    mul_le_mul_of_nonneg_right (spin_bound p) (zero_le_one.trans place_large)]

end

/-! ## Time on the peak arc -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
namespace Span
variable (g : Span p C X)
include g

def outTime := (g.side p₁).time X
def backTime := -(g.side m₁).time X

theorem episode (i : e^2=1) :
    actual (g.side i) 1 X=omega0*(g.side i).time X := by
  let d := g.side i
  have v (x : ℝ) (j : x∈uIcc 0 X) : HasDerivAt d.time (d.r x/omega0) x := by
    rw [uIcc_of_le g.pos.le] at j
    exact Dial.dtime ((g.live i).active j)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt v
    ((d.r_c.div_const omega0).intervalIntegrable 0 X)
  rw [intervalIntegral.integral_div,d.time_zero,sub_zero,div_eq_iff omega0_pos.ne'] at h
  unfold actual
  simp only [pow_one]
  exact h.trans (mul_comm ..)

theorem durationBound (i : e^2=1) : omega0*(g.side i).time X≤π/2 := by
  rw [←g.episode i,actual]
  simp only [pow_one]
  have h := intervalIntegral.integral_mono_on («μ»:=volume) g.pos.le
    ((g.side i).r_c.intervalIntegrable _ _) (intervalIntegrable_const (c:=(1:ℝ)))
    (fun x _ => (g.side i).r_le x)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at h
  exact h.trans g.stop

theorem order : g.backTime<0 ∧ 0<g.outTime := by
  have k {e : ℝ} (i : e^2=1) : 0<(g.side i).time X := by
    rw [←(g.side i).time_zero]
    exact (g.side i).time.strictMono g.pos
  exact ⟨neg_neg_of_pos (k m₁),k p₁⟩

theorem duration : g.outTime-g.backTime≤π/omega0 := by
  rw [le_div_iff₀ omega0_pos]
  unfold outTime backTime
  linarith only [g.durationBound p₁,g.durationBound m₁]

theorem separation :
    D*(2-21878*C^3*μ p^2)≤|g.outTime-(g.backTime+p.length)| := by
  have h := p.lipschitz g.outTime (g.backTime+p.length)
  rw [p.closed _,Real.dist_eq] at h
  exact g.displacement.trans h

end Span

end

/-! ## Placement in a single closed period and the length estimate -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
structure Lap (p : Profile) (C X : ℝ) : Prop extends Span p C X where
  high : 1≤p.H
  inside : toSpan.outTime≤toSpan.backTime+p.length

theorem uniform_lap :
    ∀ᶠ C in atTop, ∀ᶠ H in atTop, ∀ p : Profile, H≤p.H → ∃ X, Lap p C X := by
  filter_upwards [uniform_budget] with C m
  let B := (π/omega0-2*D+minLength)/2
  have h : π/omega0-2*D<B := by unfold B;linarith only [one_lap_margin]
  obtain ⟨T,t⟩ := lower_length (show B<minLength by unfold B;linarith only [one_lap_margin])
  have a : ∃ R, ∀ p : Profile, R≤p.H → π/omega0-D*(2-21878*C^3*μ p^2)<B := by
    apply by_large_sequence
    intro P u v
    have l := mesh_limit (P:=P) (Real.tendsto_sqrt_atTop.comp u)
    have y : Tendsto (fun n => π/omega0-D*(2-21878*C^3*μ (P n)^2)) atTop
        (𝓝 (π/omega0-2*D)) := by
      simpa only [show (0:ℝ)^2=0 by norm_num,mul_zero,sub_zero,mul_comm D 2] using
        (tendsto_const_nhds (x:=π/omega0)).sub (((tendsto_const_nhds (x:=(2:ℝ))).sub
          ((l.pow 2).const_mul (21878*C^3))).const_mul D)
    obtain ⟨n,e⟩ := (y.eventually (gt_mem_nhds h)).exists
    exact v n e
  obtain ⟨R,r⟩ := a
  filter_upwards [m,eventually_ge_atTop T,eventually_ge_atTop R,eventually_ge_atTop 1]
    with H k i j w
  intro p f
  obtain ⟨X,g⟩ := (k p f).span
  refine ⟨X,g,w.trans f,?_⟩
  by_contra! z
  have b := g.separation
  rw [abs_of_pos (sub_pos.mpr z)] at b
  linarith only [r p (j.trans f),t p (i.trans f),b,g.duration]

def lengthError (C : ℝ) := 21878*D*C^3+274008*C^5/omega0

theorem Lap.length (g : Lap p C X) :
    2*D+2*ideal (axis p) 1 (π/2)/omega0≤p.length+lengthError C*μ p^2 := by
  have e := g.separation
  rw [abs_of_nonpos (sub_nonpos.mpr g.inside)] at e
  have u := g.moments (n:=1) (by decide) (by decide)
  rw [g.episode p₁,g.episode m₁] at u
  unfold Span.outTime Span.backTime at e
  unfold lengthError
  apply le_of_mul_le_mul_left _ omega0_pos
  rw [mul_add,mul_div_cancel₀ _ omega0_pos.ne',mul_add,←mul_assoc omega0 _ (μ p^2),
    mul_add omega0 (21878*D*C^3),mul_div_cancel₀ _ omega0_pos.ne']
  linarith only [u,mul_le_mul_of_nonneg_left e omega0_pos.le]

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.one_lap_margin
#print axioms ClosedSimilarity.Limits.Remainders.spin_bound
#print axioms ClosedSimilarity.Limits.Remainders.uniform_budget
#print axioms ClosedSimilarity.Limits.Remainders.Span.episode
#print axioms ClosedSimilarity.Limits.Remainders.Span.duration
#print axioms ClosedSimilarity.Limits.Remainders.Span.separation
#print axioms ClosedSimilarity.Limits.Remainders.uniform_lap
#print axioms ClosedSimilarity.Limits.Remainders.Lap.length
