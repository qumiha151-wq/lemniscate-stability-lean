import Migration.Carrier.LengthFrame.IntrinsicMotion

/-! # Initial angular criteria for complete separation under a free motion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LengthFrame

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
open RelativeGraph
variable {δ : ℝ} {z : ℂ} {V : ℝ → ℝ → ℝ}

def window (γ : ℝ → ℂ) (a : ℝ) (z : ℂ) (x : ℝ) := Stress.radial a (γ x-z)
def localBending (γ : ℝ → ℂ) (a : ℝ) (z : ℂ) :=
  (∫ x in (0:ℝ)..2*π, window γ a z x^3 * Flow.curvature γ x^2 * Flow.speed γ x)/2
def localLength (γ : ℝ → ℂ) (a : ℝ) (z : ℂ) :=
  ∫ x in (0:ℝ)..2*π, (max (window γ a z x-1/2) 0)^2 * Flow.speed γ x
def localError (γ : ℝ → ℂ) (V : ℝ → ℝ → ℝ) (x : ℝ) :=
  ((γ x).im - V 0 (γ x).re)^2 +
    ((Flow.tangent γ x).im - spatial V 1 0 (γ x).re*(Flow.tangent γ x).re)^2

variable (h : Forward γ X)
include h

theorem start_bending (a : ℝ) (z : ℂ) :
    ((chart h).track ((chart h).ball a z)).P 0=localBending γ a z := by
  let p := chart h
  let f := fun s => Stress.radial a (p.γ 0 s-z)^3 * p.K 0 s^2
  have e := integrate_start h f (fun x => window γ a z x^3*Flow.curvature γ x^2) (by
    intro x
    simp only [f,p,chart_start h,chart_curvature h,window])
  exact congrArg (· /2) e

theorem start_length (a : ℝ) (z : ℂ) :
    ((chart h).track ((chart h).ball a z)).J 0=localLength γ a z := by
  exact integrate_start h (fun s => (max (Stress.radial a ((chart h).γ 0 s-z)-1/2) 0)^2)
    (fun x => (max (window γ a z x-1/2) 0)^2)
    (fun x => by rw [chart_start h,window])

theorem start_error (x : ℝ) :
    gapSq (chart h) V 0 (distance X 0 x)=localError γ V x := by
  simp only [gapSq,trace,ord,absc,tilt,cosT,sinT,proj,chart_start h,chart_tangent h,localError]

end

/-! ## Local comparison directly in the initial angle -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
open RelativeGraph
variable {δ : ℝ} {z : ℂ} {V : ℝ → ℝ → ℝ}

/-- Conditions that can be checked on a single closed parametrized curve
before solving the evolution. V may depend on the candidate terminal point. -/
structure Matches (γ : ℝ → ℂ) (δ : ℝ) (z : ℂ) (V : ℝ → ℝ → ℝ) : Prop where
  bending : localBending γ (δ^4) z ≤ δ^18
  length : δ^5*localLength γ (δ^4) z ≤ 1
  graph : Trial V
  shallow : Shallow V (δ^3)
  close : ∀ x, δ^4*‖γ x-z‖≤2 → localError γ V x≤δ^82

variable (h : Forward γ X)
include h

theorem probe (i : 0<S) (d : Tiny δ) (u : 2560000*δ*S≤1) (e : Matches γ δ z V) :
    Probe (chart h) S δ z V := by
  refine ⟨d,u,chart_flow h i,?_,?_,e.graph,e.shallow,?_⟩
  · unfold disk
    rw [start_bending]
    exact e.bending
  · unfold disk
    rw [start_length]
    exact e.length
  intro s k
  obtain ⟨x,rfl⟩ := distance_onto h 0 s
  rw [start_error]
  unfold near at k
  rw [chart_start h] at k
  exact e.close x k

theorem local_height (i : 0<S) (d : Tiny δ) (u : 2560000*δ*S≤1) (e : Matches γ δ z V)
    (r : z∈Set.range (X S)) :
    |z.im - V S z.re|≤δ^37 := by
  rw [←chart_image h S] at r
  obtain ⟨s,p⟩ := r
  exact (probe h i d u e).accuracy p

theorem avoid (i : 0<S) (p : 0<a) (k : 100000*S*a^4≤1)
    (n : ∀ x, 2 ≤ a*‖γ x-z‖) (v : 160*localBending γ a z≤a) :
    z∉Set.range (X S) := by
  rw [←chart_image h S]
  rintro ⟨s,e⟩
  apply (chart_flow h i).avoid_by_bending p z k _ _ ⟨i,le_rfl⟩ s e
  · intro r
    obtain ⟨x,rfl⟩ := distance_onto h 0 r
    rw [chart_start h]
    exact n x
  rw [←start_bending h] at v
  exact v

end

/-! ## A sufficient condition on a single initial curve for complete separation -/

section
open Collar Modulation MaterialPhase
variable {γ : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ} {a b t x s q S : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
open RelativeGraph
variable {δ : ℝ} {z : ℂ} {V : ℝ → ℝ → ℝ}

def Contact (γ : ℝ → ℂ) (δ : ℝ) (z : ℂ) :=
  ∃ x, δ^4 * ‖γ x-z‖ ≤ 2

/-- A single template can be used separately for each relevant point.
No exact graph is needed for disks disjoint from the initial image. -/
structure Ready (γ : ℝ → ℂ) (S δ : ℝ) : Prop where
  duration : 0<S
  tiny : Tiny δ
  time : 2560000*δ*S≤1
  bending : ∀ z : ℂ, z.im≤0 → localBending γ (δ^4) z≤δ^18
  length : ∀ z : ℂ, z.im≤0 → Contact γ δ z → δ^5*localLength γ (δ^4) z≤1
  reference : ∀ z : ℂ, z.im≤0 → Contact γ δ z →
    ∃ V, Trial V ∧ Shallow V (δ^3) ∧ δ^37<V S z.re ∧
      ∀ x, δ^4*‖γ x-z‖≤2 → localError γ V x≤δ^82

namespace Ready
variable (k : Ready γ S δ)
include k

theorem contact (h : Forward γ X) (y : z.im≤0) (m : z∈Set.range (X S)) :
    Contact γ δ z := by
  have d := k.tiny.pos
  by_contra f
  apply avoid h k.duration (pow_pos d 4) _ (fun x => le_of_not_ge (fun q => f ⟨x,q⟩)) _ m
  · have a := k.duration
    have r := pow_le_of_le_one d.le k.tiny.unit (by decide : 16≠0)
    linarith only [k.time,mul_le_mul_of_nonneg_left r a.le,mul_pos d a]
  have l := pow_le_pow_of_le_one d.le k.tiny.unit (by decide : 5≤18)
  have b : 160*δ≤1 := by linarith only [d,k.tiny.small]
  linarith only [k.bending z y,l,mul_le_mul_of_nonneg_right b (by positivity : 0≤δ^4)]

theorem positive (h : Forward γ X) (q : ℝ) : 0<(X S q).im := by
  by_contra! f
  have m : X S q∈Set.range (X S) := ⟨q,rfl⟩
  have a := k.contact h f m
  obtain ⟨V,p,b,r,u⟩ := k.reference _ f a
  have e : Matches γ δ (X S q) V := ⟨k.bending _ f,k.length _ f a,p,b,u⟩
  linarith only [f,r,(abs_le.mp (local_height h k.duration k.tiny k.time e m)).1]

theorem rises (h : Forward γ X) : MatchedFlow.Rises X := ⟨S,k.duration,k.positive h⟩

end Ready

end

end LengthFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LengthFrame.start_bending
#print axioms MigrationGeometry.Carrier.LengthFrame.start_length
#print axioms MigrationGeometry.Carrier.LengthFrame.start_error
#print axioms MigrationGeometry.Carrier.LengthFrame.probe
#print axioms MigrationGeometry.Carrier.LengthFrame.local_height
#print axioms MigrationGeometry.Carrier.LengthFrame.avoid
#print axioms MigrationGeometry.Carrier.LengthFrame.Ready.positive
#print axioms MigrationGeometry.Carrier.LengthFrame.Ready.rises
