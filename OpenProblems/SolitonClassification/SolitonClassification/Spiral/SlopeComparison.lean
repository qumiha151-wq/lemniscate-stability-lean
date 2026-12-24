import SolitonClassification.Spiral.LinearDeparture

/-! # One-sided comparison for an approximate linear equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {x v f : ℝ → ℝ} {T δ ε s t : ℝ}

/-- A scalar comparison for an approximate equation x''' = t x.
Only lower differential bounds are needed. -/
structure Probe (T δ : ℝ) (x v f : ℝ → ℝ) : Prop where
  length : 0≤T
  tolerance : 0≤δ
  origin : x 0=0
  force : f 0=0
  dx : ∀ t, HasDerivAt x (v t) t
  dv : ∀ t ∈ Icc (0:ℝ) T, ∃ m, HasDerivAt v m t ∧ f t-δ≤m
  df : ∀ t ∈ Icc (0:ℝ) T, ∃ m, HasDerivAt f m t ∧ t*x t-δ≤m

namespace Probe
variable (p : Probe T δ x v f)
include p

theorem rise (u : 0≤t) (w : ∀ s ∈ Icc (0:ℝ) t, ε ≤ v s) : ε*t ≤ x t := by
  have a := Ray.rises (f:=fun r => x r-ε*r) u (by
    intro s i
    exact ⟨_, (p.dx s).sub (hasDerivAt_const_mul ε),sub_nonneg.mpr (w s i)⟩)
  rw [p.origin,mul_zero,sub_zero] at a
  exact sub_nonneg.mp a

theorem lower (j : t ∈ Icc (0:ℝ) T) (w : ∀ s ∈ Icc (0:ℝ) t, 0≤v s) :
    -(δ*T) ≤ f t := by
  have a := Ray.rises (f:=fun r => f r+δ*r) j.1 (by
    intro s i
    obtain ⟨m,g,e⟩ := p.df _ ⟨i.1,i.2.trans j.2⟩
    have k := p.rise i.1 (ε:=0) (fun r n => w r ⟨n.1,n.2.trans i.2⟩)
    rw [zero_mul] at k
    exact ⟨_,g.add (hasDerivAt_const_mul δ),by linarith only [e,mul_nonneg i.1 k]⟩)
  rw [p.force,mul_zero] at a
  linarith only [a,mul_le_mul_of_nonneg_left j.2 p.tolerance]

theorem maintained (y : 0<ε) (u : ε≤v 0) (l : (δ*T+δ)*T<ε/2)
    (j : t ∈ Icc (0:ℝ) T) : ε/2 < v t := by
  have c : ContinuousOn (fun r => -v r) (Icc (0:ℝ) T) := by
    intro s i
    obtain ⟨_,a,_⟩ := p.dv s i
    exact a.continuousAt.neg.continuousWithinAt
  apply neg_lt_neg_iff.mp
  apply Ray.fence c _ _ _ j
  · linarith only [u,y]
  intro s i w
  have a := Ray.rises (f:=fun r => v r+(δ*T+δ)*r) i.1 (by
    intro r k
    have z : r ∈ Icc (0:ℝ) T := ⟨k.1,k.2.trans i.2⟩
    obtain ⟨m,g,e⟩ := p.dv r z
    have m := p.lower z (fun a b => by linarith only [w a ⟨b.1,b.2.trans k.2⟩,y])
    exact ⟨_,g.add (hasDerivAt_const_mul (δ*T+δ)),by linarith only [e,m]⟩)
  rw [mul_zero,add_zero] at a
  have m := mul_le_mul_of_nonneg_left i.2 (add_nonneg (mul_nonneg p.tolerance p.length) p.tolerance)
  linarith only [a,m,l,u]

theorem growth (y : 0<ε) (u : ε≤v 0) (l : (δ*T+δ)*T<ε/2) :
    ε/2*T ≤ x T :=
  p.rise p.length (fun _ i => (p.maintained y u l i).le)

end Probe

end

/-! ## Exact error equations and amplification of a slope discrepancy -/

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

namespace Arc
variable (w : Arc L A q K)

def gapK (t : ℝ) := w.x.k t/w.b-Kernel.H t
def gapV (t : ℝ) := w.x.v t/w.b-Kernel.V t
def gapF (t : ℝ) := F w.x t/w.b-Kernel.F t

theorem dGapK (t : ℝ) : HasDerivAt w.gapK (w.gapV t) t :=
  ((w.x.dk t).div_const _).sub (Kernel.dH _)

theorem dGapV (t : ℝ) : HasDerivAt w.gapV
    (w.gapF t - w.x.k t^3/2/w.b) t := by
  apply (((bend w.x t).div_const w.b).sub (Kernel.dV t)).congr_deriv
  unfold gapF
  ring

theorem dGapF (b : 0<w.b) (t : ℝ) : HasDerivAt w.gapF
    (t*w.gapK t + w.x.k t/w.b*(G w.x t-t)) t := by
  apply (((dF w.x t).div_const w.b).sub (Kernel.dF t)).congr_deriv
  unfold gapK
  field_simp
  ring

theorem probe (b : 0<w.b) (u : 0≤T) (g : |σ|=1)
    (j : Near w.x T M) (m : 0≤M) :
    Probe T ((M^3+M^2)/w.b) (fun t => σ*w.gapK t)
      (fun t => σ*w.gapV t) (fun t => σ*w.gapF t) := by
  have r := (initial w.b w.c).1
  change Pin w.x 0 at r
  refine ⟨u,by positivity,?_,?_,fun t => (w.dGapK t).const_mul σ,?_,?_⟩
  · simp [gapK,r.inflection]
  · simp [gapF,F,r.normal,r.tangent]
  · intro t i
    refine ⟨_,(w.dGapV t).const_mul σ,?_⟩
    have h : σ*w.x.k t^3 ≤ M^3 := by
      apply (le_abs_self _).trans
      rw [abs_mul,g,one_mul,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (j.k t i) _
    field_simp
    linarith only [h,pow_nonneg m 3,sq_nonneg M]
  · intro t i
    refine ⟨_,(w.dGapF b t).const_mul σ,?_⟩
    have h : -M^2 ≤ σ*w.x.k t*(G w.x t-t) := by
      apply neg_le_of_abs_le
      rw [abs_mul,abs_mul,g,one_mul,sq]
      exact mul_le_mul (j.k t i) (j.g t i) (abs_nonneg _) m
    field_simp
    linarith only [h,pow_nonneg m 3]

theorem forced (b : 0<w.b) (u : 0≤T) (j : Near w.x T M) (m : 0≤M)
    (p : 0<ε) (f : ε≤|w.gapV 0|)
    (l : ((M^3+M^2)/w.b*T+(M^3+M^2)/w.b)*T<ε/2) : ε/2*T ≤ |w.gapK T| := by
  rcases le_total 0 (w.gapV 0) with s|s
  · rw [abs_of_nonneg s] at f
    have e := (w.probe b u (σ:=1) (by norm_num) j m).growth p (by simpa) l
    exact e.trans (by simp [le_abs_self])
  · rw [abs_of_nonpos s] at f
    have e := (w.probe b u (σ:=-1) (by norm_num) j m).growth p (by simpa) l
    exact e.trans (by simp [neg_le_abs])

end Arc

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Probe.lower
#print axioms ClosedSimilarity.Limits.Spiral.Probe.growth
#print axioms ClosedSimilarity.Limits.Spiral.Arc.probe
#print axioms ClosedSimilarity.Limits.Spiral.Arc.forced
