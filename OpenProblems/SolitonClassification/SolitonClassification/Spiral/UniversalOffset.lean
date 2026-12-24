import SolitonClassification.Spiral.InletSeparation
import SolitonClassification.IncomingSign

/-! # A strict negative scattering coefficient independent of the departure section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

namespace Inlet
variable (e : Inlet q p)
include e

theorem triple (n : t≤0) : 0 < ice p t 0 ∧ 0 < ice p t 1 ∧ 0 < -ice p t 2 := by
  let y := originJet (ice p t)
  have a : 0<y.u := e.positive n
  have m : 3*y.Z≤y.A := by
    have h := e.toCalm.cone axis_calm n
    rw [show compareJet p axis t=y by
      rw [compareJet,axis_eq];simp [axis,diffJet,y,originJet]] at h
    exact h
  have z {x : ℝ} (w : (3*x-y.u)^2≤2*y.Z) : 0<x := by
    by_contra! j
    have l := pow_le_pow_left₀ a.le (show y.u≤-(3*x-y.u) by linarith only [j]) 2
    rw [neg_sq] at l
    unfold Ray.Jet.A at m
    linarith only [l,m,w,sq_pos_of_pos a]
  exact ⟨z y.deviations.1,z y.deviations.2.1,z y.deviations.2.2⟩

def lift (p : Vector4) (t : ℝ) := Real.arcsin (-ice p 0 2) + ∫ s in (0:ℝ)..t, ice p s 0

omit e in
theorem lift_d (p : Vector4) (t : ℝ) : HasDerivAt (lift p) (ice p t 0) t := by
  have c : Continuous (fun s => ice p s 0) := continuous_iff_continuousAt.mpr
    fun s => (ice_k p s).continuousAt
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add _

theorem start : Real.sin (lift p 0) = -ice p 0 2 ∧ Real.cos (lift p 0) = ice p 0 3 := by
  have k := abs_le.mp (e.toCalm.bounds (t:=0) le_rfl).2.2.1
  simp only [lift,intervalIntegral.integral_same,add_zero]
  refine ⟨Real.sin_arcsin (by linarith) (by linarith),?_⟩
  rw [Real.cos_arcsin,neg_sq,show 1 - ice p 0 2 ^ 2 = ice p 0 3 ^ 2 by
    linarith only [e.toCalm.unit 0]]
  exact Real.sqrt_sq (by linarith only [e.toCalm.vertical (t:=0) le_rfl])
end Inlet

end

/-! ## A real lift on the complete orbit and its quadrant on the incoming part -/

section
open RadialTurns
variable {a b L t r s l d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

namespace Inlet
variable (e : Inlet q p)
include e

theorem circular (t : ℝ) : Real.sin (lift p t) = -ice p t 2 ∧ Real.cos (lift p t) = ice p t 3 := by
  let d (s : ℝ) := (Real.sin (lift p s)+ice p s 2)^2+(Real.cos (lift p s)-ice p s 3)^2
  have j (s : ℝ) : HasDerivAt d 0 s := by
    have f := (lift_d p s).sin.add (ice_p p s)
    have g := (lift_d p s).cos.sub (ice_q p s)
    apply ((f.pow 2).add (g.pow 2)).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.add_apply,Pi.sub_apply]
    ring
  have a := is_const_of_deriv_eq_zero (fun r => (j r).differentiableAt)
    (fun r => (j r).deriv) t 0
  have h : d 0=0 := by simp [d,e.start.1,e.start.2]
  have k := a.trans h
  unfold d at k
  obtain ⟨m,n⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp k
  exact ⟨eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp m),sub_eq_zero.mp (sq_eq_zero_iff.mp n)⟩

theorem quadrant (n : t≤0) : 0<lift p t ∧ lift p t ≤ π/2 := by
  have u : 0<lift p 0 := by
    simp only [lift,intervalIntegral.integral_same,add_zero]
    exact Real.arcsin_pos.mpr (e.triple le_rfl).2.2
  constructor
  · by_contra! a
    have k : Continuous (lift p) := continuous_iff_continuousAt.mpr fun s => (lift_d p s).continuousAt
    obtain ⟨r,i,v⟩ := intermediate_value_Icc n k.continuousOn ⟨a,u.le⟩
    have f := (e.circular r).1
    rw [v,Real.sin_zero] at f
    exact (e.triple i.2).2.2.ne f
  · refine (Ray.rises (f := lift p) n (fun s h => ⟨_,lift_d p s,(e.triple h.2).1.le⟩)).trans ?_
    simpa [lift] using Real.arcsin_le_pi_div_two (-ice p 0 2)

theorem angle_zero : Tendsto (lift p) atBot (𝓝 0) := by
  have g : Tendsto (fun s => -ice p s 2) atBot (𝓝 0) := by
    simpa [axis] using (tendsto_pi_nhds.mp e.back 2).neg
  have h := (Real.continuous_arcsin.tendsto _).comp g
  rw [Real.arcsin_zero] at h
  apply h.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  change Real.arcsin (-ice p t 2)=_
  rw [← (e.circular t).1]
  obtain ⟨a,b⟩ := e.quadrant ht
  exact Real.arcsin_sin (by linarith only [a,Real.pi_pos]) b

end Inlet

end

/-! ## A strict signed scattering constant for every matched trajectory -/

section
open RadialTurns
variable {a b L t r s l d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

namespace Inlet
variable (e : Inlet q p)
include e

def incoming : FrozenStress.Incoming e.toCalm.orbit where
  θ := lift p
  dθ := lift_d p
  fs t := (e.circular t).1.symm
  gc t := (e.circular t).2.symm
  angle := e.angle_zero
  curv := tendsto_pi_nhds.mp e.back 0
  slope := tendsto_pi_nhds.mp e.back 1
  germ := by
    filter_upwards [eventually_le_atBot (0:ℝ)] with t h
    exact ⟨(e.quadrant h).1,(e.triple h).1,by linarith only [(e.quadrant h).2,Real.pi_pos]⟩

theorem signed :
    ∃ C : ℝ, C ≤ -1/100 ∧ Tendsto e.toCalm.orbit.rawI atTop (𝓝 C) ∧
      Tendsto e.toCalm.orbit.h atTop atTop ∧ Tendsto e.toCalm.orbit.amplitude atTop atTop ∧
      Tendsto e.toCalm.orbit.along atTop (𝓝 (-1)) ∧
      Tendsto e.toCalm.orbit.across atTop (𝓝 0) := e.incoming.signed_limit

end Inlet

end

/-! ## Existence, uniqueness and convergence without a subsequence or branch choice -/

section
open RadialTurns
variable {a b L t r s l d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

theorem attain (e : Box L A q K) :
    ∃ z : ℕ → Arc L A q K, Far z 0 := by
  let R (i : ℕ) := threshold L A q + 1 + i
  have l (i : ℕ) : threshold L A q < R i := by
    unfold R
    linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have a : |(0:ℝ)| ≤ allowance L A q := by rw [abs_zero]; exact e.allowed.le
  choose c h k using fun i => e.depart a (l i)
  have g : |(0:ℝ)| ≤ A := by rw [abs_zero];exact e.cap.le
  refine ⟨fun i => ⟨0,c i,R i,e,g,h i,k i⟩,?_,?_⟩
  · change Tendsto R atTop atTop
    rw [tendsto_atTop]
    intro y
    obtain ⟨m,b⟩ := exists_nat_gt (y-(threshold L A q+1))
    filter_upwards [eventually_ge_atTop m] with n j
    unfold R
    linarith only [b,Nat.cast_le (α:=ℝ) |>.mpr j]
  · change Tendsto (fun i => (0:ℝ)*R i^2) atTop (𝓝 0)
    simp

theorem inlet_exists (a : 0<q) (b : q≤1/10^12) : ∃! p, Inlet q p := by
  obtain ⟨A,K,h⟩ := boxes (L:=1000) le_rfl a b
  obtain ⟨z,e⟩ := attain h
  obtain ⟨p,_,_,k⟩ := e.compact
  exact ⟨p,k.inlet,fun _ j => j.unique k.inlet⟩

theorem Far.matched (f : Far z B) (e : Inlet q p) : Match z B p := by
  refine ⟨f,?_⟩
  by_contra h
  obtain ⟨S,s,u⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  choose φ a b using frequently_atTop.mp u
  have v : Tendsto φ atTop atTop := tendsto_atTop_mono a tendsto_id
  obtain ⟨w,ψ,_,k⟩ := (f.sub v).compact
  obtain rfl := k.inlet.unique e
  obtain ⟨n,i⟩ := (k.seed.eventually_mem s).exists
  exact b (ψ n) i

theorem Far.full_limit (f : Far z B) :
    ∃ p, Inlet q p ∧ Match z B p ∧
      ∀ {t : ℝ} {y : ℕ → ℝ}, Tendsto y atTop (𝓝 t) →
        Tendsto (fun n => (z n).zoom (y n)) atTop (𝓝 (ice p t)) := by
  obtain ⟨p,_,_,e⟩ := f.compact
  exact ⟨p,e.inlet,f.matched e.inlet,fun {_} {_} h => (f.matched e.inlet).zoom h⟩

end

/-! ## Changing the small section translates the orbit and leaves its coefficient unchanged -/

section
open RadialTurns
variable {a b L t r s l d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

namespace Inlet
variable (e : Inlet q p)
include e

theorem translate {r : ℝ} (g : Inlet r v) (j : r≤q) :
    ∃ s ≤ 0, ∀ t : ℝ, ice v t=ice p (s+t) := by
  have c : Continuous (fun v : Vector4 => (originJet v).u) := by
    simp only [originJet,Ray.Jet.u]
    fun_prop
  have k : Tendsto (fun s => (originJet (ice p s)).u) atBot (𝓝 0) := by
    simpa [axis,originJet,Ray.Jet.u,Function.comp_def] using (c.tendsto _).comp e.back
  obtain ⟨a,h,m⟩ := ((eventually_le_atBot (0:ℝ)).and (k.eventually_lt_const g.pos)).exists
  have b : Continuous (ice p) := continuous_iff_continuousAt.mpr
    fun t => (travel_d 0 0 p t).continuousAt
  obtain ⟨s,i,w⟩ := intermediate_value_Icc h (c.comp b).continuousOn
    ⟨m.le,j.trans e.section_value.ge⟩
  have y (t : ℝ) : ice (ice p s) t = ice p (s+t) := (shift (travel_d 0 0 p) _ _).symm
  have z : Inlet r (ice p s) := by
    refine ⟨⟨?_,?_⟩,g.pos,?_⟩
    · exact (e.back.comp (tendsto_atBot_add_const_left atBot s tendsto_id)).congr
        (fun t => (y t).symm)
    · intro t ht
      rw [y]
      exact e.small _ (add_nonpos i.2 ht)
    · rw [y,add_zero]
      exact w
  exact ⟨s,i.2,by rw [g.unique z];exact y⟩

def coefficient : ℝ := e.signed.choose

theorem negative : e.coefficient ≤ -1/100 := e.signed.choose_spec.1

theorem limit : Tendsto e.toCalm.orbit.rawI atTop (𝓝 e.coefficient) :=
  e.signed.choose_spec.2.1

theorem agree_le {r : ℝ} (g : Inlet r v) (j : r≤q) : e.coefficient=g.coefficient := by
  obtain ⟨s,_,k⟩ := e.translate g j
  have a (t : ℝ) : e.toCalm.orbit.rawI (s+t) = g.toCalm.orbit.rawI t := by
    simp only [FrozenStress.Orbit.rawI,FrozenStress.Orbit.root,FrozenStress.Orbit.amplitude,
      FrozenStress.Orbit.across,FrozenStress.Orbit.transverse,Calm.orbit,k]
  exact tendsto_nhds_unique
    ((e.limit.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).congr a) g.limit

theorem agree {r : ℝ} (g : Inlet r v) : e.coefficient=g.coefficient := by
  rcases le_total r q with j|j
  · exact e.agree_le g j
  · exact (g.agree_le e j).symm

end Inlet

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Inlet.triple
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.start
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.circular
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.angle_zero
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.signed
#print axioms ClosedSimilarity.Limits.Spiral.inlet_exists
#print axioms ClosedSimilarity.Limits.Spiral.Far.full_limit
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.translate
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.negative
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.agree
