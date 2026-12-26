import SolitonClassification.NearMinimum.EndpointVariations

/-! # The homogeneous past equation and a boundary estimate with linear growth -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage

namespace Past
variable {v : Vector4} {Y : ℝ → Vector4} {σ q β x t C L a b H : ℝ}
variable {f g : Leg} {h : ℝ → ℝ}

def weight (t : ℝ) := (32-t)^2

theorem slow (k : b≤0) : Weight weight a b := by
  have j {x} (i : x∈Icc a b) : 32≤32-x := by linarith only [i.2,k]
  refine ⟨fun _ i => pow_pos (lt_of_lt_of_le (by norm_num) (j i)) _,?_⟩
  intro x i
  have l := j i
  refine ⟨-2*(32-x),(((hasDerivAt_id' x).const_sub 32).pow 2).congr_deriv (by ring),?_⟩
  rw [abs_of_nonpos (by linarith only [l] : -2*(32-x)≤0),weight]
  nlinarith only [l]

def LinearGrowth (f : Leg) :=
  ∃ H≥0, ∀ t≤0, |f.k t|≤H*(32-t) ∧ |f.v t|≤H*(32-t) ∧ |f.F t|≤H*(32-t)

theorem LinearGrowth.early (u : LinearGrowth f) (p : 0<L) (x : ℝ) :
    ∃ a≤x, √(f.size a)≤L*weight a := by
  obtain ⟨H,y,m⟩ := u
  let a := min x (-(3*H/L))
  have i : a≤-(3*H/L) := min_le_right _ _
  have n := div_nonneg (by positivity : 0≤3*H) p.le
  have o : a≤0 := by linarith only [i,n]
  have r : 0≤32-a := by linarith only [o]
  have e := (div_le_iff₀ p).mp (show 3*H/L≤32-a by linarith only [i])
  obtain ⟨x₁,x₂,x₃⟩ := m a o
  have j {z : ℝ} (u : |z|≤H*(32-a)) : z^2≤(H*(32-a))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) u 2
  refine ⟨a,min_le_left _ _,le_trans (b:=3*(H*(32-a))) ?_ ?_⟩
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    unfold Leg.size
    linarith only [j x₁,j x₂,j x₃,sq_nonneg (H*(32-a))]
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right e r]

theorem late (k : ContinuousAt f.total 0) (z : f.total 0=0) (i : x<0) (p : 0<L) :
    ∃ b∈Ioo x 0, |f.total b|≤L*weight b := by
  have h := k.tendsto.abs
  rw [z,abs_zero] at h
  have a := h.mono_left (nhdsWithin_le_nhds (s:=Iio 0))
  obtain ⟨b,u,v,w⟩ := ((a.eventually_lt_const p).and
    (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt i).and
      (self_mem_nhdsWithin (s:=Iio (0:ℝ))))).exists
  change b<0 at w
  exact ⟨b,⟨v,w⟩,u.le.trans (le_mul_of_one_le_right p.le
    (one_le_pow₀ (show 1≤32-b by linarith)))⟩

end Past
end Passage

end

/-! ## No nonzero past solution with a small cyclic perturbation and zero terminal sum -/

section
open Excess Spiral
namespace Passage

namespace Past
variable {v : Vector4} {Y : ℝ → Vector4} {σ q β x t C L a b H : ℝ}
variable {f g : Leg} {h : ℝ → ℝ}

/-- An arbitrary subcritical forcing estimate on every negative segment suffices.
Only continuity at the terminal time is needed. -/
theorem zero (g : LinearGrowth f) (c : Continuous f.size) (k : ContinuousAt f.total 0)
    (z : f.total 0=0)
    (v : ∀ a b, b<0 → ∀ L>0, ∀ C≥0, Capped f weight a b C →
      Forced f weight a b (L+C/20)) (i : x≤0) :
    f.k x=0 ∧ f.v x=0 ∧ f.F x=0 := by
  have m {s : ℝ} (h : s<0) : f.size s=0 := by
    have e (L : ℝ) (p : 0<L) : √(f.size s)≤20*L*weight s := by
      obtain ⟨a,l,u⟩ := g.early p s
      obtain ⟨b,r,d⟩ := late k z h p
      exact absorb (slow r.2.le) (l.trans r.1.le) c.continuousOn p.le u d
        (v a b r.2 L p) s ⟨l,r.1.le⟩
    have h := ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul 20).mul_const (weight s)
    have u := ge_of_tendsto h (eventually_mem_nhdsWithin.mono fun _ l => e _ l)
    rw [mul_zero,zero_mul] at u
    exact (Real.sqrt_eq_zero (f.size_nn s)).mp (u.antisymm (Real.sqrt_nonneg _))
  have j : f.size x=0 := by
    rcases i.eq_or_lt with rfl|r
    · have t := (c.continuousAt (x:=0)).continuousWithinAt (s:=Iio 0)
      exact tendsto_nhds_unique t (tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun _ l => (m l).symm))
    exact m r
  unfold Leg.size at j
  refine ⟨?_,?_,?_⟩ <;>
    nlinarith only [j,sq_nonneg (f.k x),sq_nonneg (f.v x),sq_nonneg (f.F x)]

end Past
end Passage

end

/-! ## The clock correction solves the homogeneous variational equation -/

section
open Excess Spiral
namespace Passage

namespace Past
variable {v : Vector4} {Y : ℝ → Vector4} {σ q β x t C L a b H : ℝ}
variable {f g : Leg} {h : ℝ → ℝ}

def track (v : Vector4) : Leg :=
  ⟨fun s => ice v s 0,fun s => ice v s 1,fun s => -ice v s 2,fun s => ice v s 3⟩

def velocity (v : Vector4) : Leg :=
  let f := track v
  ⟨f.v,fun s => f.F s-f.k s^3/2,fun s => f.G s*f.k s,fun s => -f.k s*f.F s⟩

theorem dk (v : Vector4) (t : ℝ) : HasDerivAt (track v).k ((velocity v).k t) t :=
  ice_k v t

theorem dv (v : Vector4) (t : ℝ) : HasDerivAt (track v).v ((velocity v).v t) t := by
  apply (ice_v v t).congr_deriv
  simp [velocity,track];ring

theorem dF (v : Vector4) (t : ℝ) : HasDerivAt (track v).F ((velocity v).F t) t := by
  apply (ice_p v t).neg.congr_deriv
  simp [velocity,track];ring

theorem dG (v : Vector4) (t : ℝ) : HasDerivAt (track v).G ((velocity v).G t) t := by
  apply (ice_q v t).congr_deriv
  simp [velocity,track]

structure Linear (v : Vector4) (β : ℝ) (f : Leg) : Prop where
  dk : ∀ t<0, HasDerivAt f.k (f.v t+β*(velocity v).k t) t
  dv : ∀ t<0, HasDerivAt f.v (f.F t-3*(track v).k t^2*f.k t/2+β*(velocity v).v t) t
  dF : ∀ t<0, HasDerivAt f.F
    ((track v).G t*f.k t+(track v).k t*f.G t+β*(velocity v).F t) t
  dG : ∀ t<0, HasDerivAt f.G
    (-(track v).F t*f.k t-(track v).k t*f.F t+β*(velocity v).G t) t

theorem tangent (v : Vector4) : Linear v 0 (velocity v) := by
  constructor <;> intro t _
  · apply (dv v t).congr_deriv
    simp
  · apply ((dF v t).sub (((dk v t).pow 3).div_const 2)).congr_deriv
    unfold velocity;dsimp;ring
  · apply ((dG v t).mul (dk v t)).congr_deriv
    unfold velocity;dsimp;ring
  apply ((dk v t).neg.mul (dF v t)).congr_deriv
  unfold velocity;dsimp;ring

def fixed (v : Vector4) (β : ℝ) (f : Leg) : Leg where
  k t := f.k t-β*t*(velocity v).k t
  v t := f.v t-β*t*(velocity v).v t
  F t := f.F t-β*t*(velocity v).F t
  G t := f.G t-β*t*(velocity v).G t

theorem Linear.correct (u : Linear v β f) : Linear v 0 (fixed v β f) := by
  have a := tangent v
  constructor <;> intro t i <;> have j := (hasDerivAt_id' t).const_mul β
  · apply ((u.dk t i).sub (j.mul (a.dk t i))).congr_deriv
    simp only [fixed];ring
  · apply ((u.dv t i).sub (j.mul (a.dv t i))).congr_deriv
    simp only [fixed];ring
  · apply ((u.dF t i).sub (j.mul (a.dF t i))).congr_deriv
    simp only [fixed];ring
  apply ((u.dG t i).sub (j.mul (a.dG t i))).congr_deriv
  simp only [fixed];ring

end Past
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.LinearGrowth.early
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.late
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.zero
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.tangent
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Past.Linear.correct
