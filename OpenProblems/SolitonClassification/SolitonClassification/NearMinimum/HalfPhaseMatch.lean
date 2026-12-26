import SolitonClassification.NearMinimum.HalfPhaseChart

/-! # Locate the half phase at the peak and match the physical families -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

def gridAt (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (σ S T : ℝ)
    (n : ℕ) := grid (P n) e (run (P n) (y n) e (u n)) (u n) σ S T

def endAt (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (σ S T : ℝ) (N : ℕ → ℕ)
    (n : ℕ) := stop (P n) e (run (P n) (y n) e (u n)) (u n) σ S T (N n)

def HalfInside (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (σ S T : ℝ) (N : ℕ → ℕ) :=
  ∀ᶠ n in atTop,
    let b := run (P n) (y n) e (u n)
    raw (edge (stars N n))∈Ioo (phase (P n) e b (u n) σ S)
      (phase (P n) e b (u n) σ (span (P n) b (u n) T))

structure Approach (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (σ S T : ℝ)
    (N : ℕ → ℕ) : Prop where
  beyond : Ray.center<T
  port : ∀ᶠ n in atTop, Port (P n) e (run (P n) (y n) e (u n)) (u n) σ S T
  early : Tendsto (fun n => tick (P n) (run (P n) (y n) e (u n)) (u n) S) atTop (𝓝 0)
  upper : T<endTime
  half : Tendsto (fun n => Wave.target (N n)/2/(D*(P n).A)^2) atTop (𝓝 (Ray.mass Ray.center))
  phase : ∀ t∈Ioc 0 T, Tendsto (fun n => clockScaled (P n) e σ (u n) t) atTop (𝓝 (Ray.mass t))

theorem tick_limit (a : Tendsto u atTop (𝓝 0)) (h : Tendsto r atTop atTop)
    (k : Tendsto (fun n => (P n).A) atTop atTop) (S : ℝ) :
    Tendsto (fun n => tick (P n) (r n) (u n) S) atTop (𝓝 0) := by
  have f := a.add (((Radial.fade h).div_atTop (k.const_mul_atTop D_pos)).mul_const S)
  rw [zero_mul,zero_add] at f
  exact f

theorem approach (b : Tendsto (fun n => Wave.target (N n)/(D*(P n).A)^2) atTop (𝓝 (2*Radial.massStar)))
    (a : Radial.Selected P Y W y i f v σ q u)
    (l : Ray.center<T) (h : T<endTime)
    (p : ∀ᶠ n in atTop, Port (P n) e (run (P n) (y n) e (u n)) (u n) σ S T) :
    Approach P y e u σ S T N := by
  have k := b.div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at k
  refine ⟨l,p,tick_limit a.approach a.far a.center.short.high _,h,k.congr' ?_,?_⟩
  · filter_upwards with n
    rw [div_right_comm]
  intro t d
  exact a.at_time ⟨d.1.le,d.2.trans_lt h⟩ tendsto_const_nhds
    ((a.approach.eventually_lt_const d.1).mono fun _ r => r.le)

end Cubic

end

/-! ## Convergence of the selected inverse point to the center of the limiting wave -/

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

namespace Approach
variable (a : Approach P y e u σ S T N)
include a

theorem bracket (l : 0<s) (m : s<Ray.center) (h : Ray.center<t) (g : t≤T) :
    HalfInside P y e u σ S T N ∧
    ∀ᶠ n in atTop, endAt P y e u σ S T N n∈Ioo s t := by
  have u' := h.le.trans g
  have q := a.phase s ⟨l,m.le.trans u'⟩
  have j := a.phase t ⟨cpos.trans h,g⟩
  have w := a.upper
  have d : Ray.center∈Icc 0 endTime := ⟨cpos.le,cend.le⟩
  have b := Ray.mass_strict ⟨l.le,(m.trans cend).le⟩ d m
  have c := Ray.mass_strict d ⟨(cpos.trans h).le,g.trans w.le⟩ h
  apply eventually_and.mp
  filter_upwards [a.port,a.early.eventually_lt_const l,q.eventually_lt a.half b,
    a.half.eventually_lt j c] with n i x k r
  have y := sq_pos_of_pos (mul_pos D_pos (P n).Ap)
  exact i.interval x.le g ((div_lt_div_iff_of_pos_right y).mp k)
    ((div_lt_div_iff_of_pos_right y).mp r) (m.trans h)

theorem inside : HalfInside P y e u σ S T N :=
  (a.bracket (_root_.half_pos cpos) (half_lt_self cpos) a.beyond le_rfl).1

theorem back : Tendsto (endAt P y e u σ S T N) atTop (𝓝 Ray.center) := by
  rw [tendsto_order]
  constructor
  · intro t p
    obtain ⟨s,h,k⟩ := exists_between (max_lt p cpos)
    exact (a.bracket ((le_max_right _ _).trans_lt h) k a.beyond le_rfl).2.mono
      (fun _ i => (le_max_left ..).trans_lt (h.trans i.1))
  intro t p
  obtain ⟨s,h,k⟩ := exists_between (lt_min p a.beyond)
  have m := lt_min_iff.mp k
  exact (a.bracket (_root_.half_pos cpos) (half_lt_self cpos) h m.2.le).2.mono
    (fun _ i => i.2.trans m.1)

theorem end_phase : ∀ᶠ n in atTop,
    clockPhase (P n) e σ (u n) (endAt P y e u σ S T N n)=Wave.target (N n)/2 := by
  filter_upwards [a.port,a.inside] with n p i
  exact p.end_phase i

theorem end_span : ∀ᶠ n in atTop, u n≤endAt P y e u σ S T N n ∧
    gridAt P y e u σ S T n (edge (stars N n))=
      span (P n) (run (P n) (y n) e (u n)) (u n) (endAt P y e u σ S T N n) := by
  filter_upwards [a.port,a.early.eventually_lt a.back cpos] with n k m
  exact ⟨k.start.trans m.le,stop_span _ k.pos _ _ _ _ _ _⟩

end Approach
end Cubic

end

/-! ## Equal physical place at the half phase without comparing integer branches -/

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

theorem common (a : Approach P y 1 u σ S T N) (b : Approach P y (-1) j τ S' T' N)
    (g : ∀ᶠ n in atTop, Wave.Label (P n).slow (parameter 1 (u n)) (parameter (-1) (j n)) σ τ (N n)) :
    ∀ᶠ n in atTop, parameter 1 (endAt P y 1 u σ S T N n)=
      parameter (-1) (endAt P y (-1) j τ S' T' N n) := by
  have m := b.back.const_sub (2*Ray.center)
  rw [show 2*Ray.center-Ray.center=Ray.center by ring] at m
  filter_upwards [g,a.port,a.early.eventually_lt m cpos,m.eventually_lt_const a.beyond,
    b.end_span,b.end_phase] with n i l v w x z
  exact crossed i l ⟨v.le,w.le⟩ x.1 z

theorem actual (a : Approach P y 1 u σ S T N) (b : Approach P y (-1) j τ S' T' N)
    (g : ∀ᶠ n in atTop, Wave.Label (P n).slow (parameter 1 (u n)) (parameter (-1) (j n)) σ τ (N n))
    (k : Tendsto (stars N) atTop atTop) :
    Matches (edge ∘ stars N) (ratio (stars N) (family P y 1 u))
      (ratio (stars N) (family P y (-1) j)) (family P y 1 u).angle (family P y (-1) j).angle
      (observed (stars N) (family P y 1 u) σ (gridAt P y 1 u σ S T))
      (observed (stars N) (family P y (-1) j) τ (gridAt P y (-1) j τ S' T')) :=
  physical_matches k (a.port.mono fun _ i => i.pos) (b.port.mono fun _ i => i.pos)
    a.end_span b.end_span (common a b g) σ τ

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.tick_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.approach
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Approach.back
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Approach.end_phase
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.common
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.actual
