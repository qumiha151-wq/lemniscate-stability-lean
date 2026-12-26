import SolitonClassification.NearMinimum.CentralInflection

/-! # Obtaining both orientations of the rotating family below one fixed section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
open RadialTurns
namespace Rotor
variable {L A K : ℝ} {n : ℕ}
variable (h : Trip L A q K a b n)
variable (d : Scale) (u : d.Valid h.profile)

theorem zeta_lower (l : 1/2≤d.t) (m : 1≤R) : 1/4≤zeta d R := by
  have i := d.pos
  have j := zero_lt_one.trans_le m
  have a := shrink_pos (show 0≤R^3/d.t by positivity)
  unfold zeta
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
  rw [mul_pow,cube (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_pow]
  have b : R^3/d.t ≤ 2*R^3 := by
    rw [div_le_iff₀ i]
    linarith only [mul_le_mul_of_nonneg_left l (pow_pos j 3).le]
  have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) l 3) (pow_pos j 3).le
  linarith only [b,k,one_le_pow₀ (n:=3) m]

def Positive (w : Arc L A q K) :=
  0<(Spiral.jet w.x w.R).a ∧ 0<(Spiral.jet w.x w.R).b ∧ 0<(Spiral.jet w.x w.R).c

theorem lower (l : 1/2≤d.t) {w : Arc L A q K} (p : Positive w) :
    q/128≤readout d w := by
  have v := zeta_lower d l w.rn
  have a := mul_le_mul_of_nonneg_right v p.1.le
  have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) v 2) p.2.1.le
  have c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) v 3) p.2.2.le
  have s := w.mark.tip
  unfold Ray.Jet.u at s
  unfold readout
  dsimp
  linarith only [s,a,k,c,p.1,p.2.1,p.2.2]

theorem exit_at (o : Outgoing h.arc) (p : Positive h.arc) (j : d.t∈Icc (1/2) 2)
    (b : ε≤q/128) : ExitAt (d.image h.profile u) (4*A) ε := by
  refine ⟨low h d u j.2,_,passage h d u o,?_⟩
  intro x f e i
  have l : ε≤|d.σ*readout d h.arc| := by
    rw [abs_mul,←Real.sqrt_sq_eq_abs d.σ,d.sign,Real.sqrt_one,one_mul]
    exact (b.trans (lower d j.1 p)).trans (le_abs_self _)
  rcases sq_eq_one_iff.mp i with rfl|rfl
  · rwa [tip_forward h d u f]
  rwa [tip_backward h d u f]

end Rotor
end Radial

end

/-! ## Uniform verification of the rotating first-section hypotheses -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
namespace Rotor
variable {L A K : ℝ} {n : ℕ}
variable (f : Family L A q K a b)

theorem departure : ∀ᶠ i in atTop, Positive (f.arc i) := by
  obtain ⟨_,g,_⟩ := f.inlet
  obtain ⟨_,h,k,_⟩ := (f.far g).full_limit
  obtain ⟨a,b,c⟩ := h.triple (t:=0) le_rfl
  have j := tendsto_pi_nhds.mp (k.value 0)
  filter_upwards [(j 0).eventually_const_lt a,(j 1).eventually_const_lt b,
    (j 2).neg.eventually_const_lt c] with n u v w
  rw [Positive,←(f.arc n).tip_jet]
  exact ⟨u,v,w⟩

theorem exits (i : σ^2=1) (l : ε≤q/128) :
    ∀ᶠ n in atTop, ExitAt (units f.profile i n) (4*A) ε := by
  obtain ⟨_,g,_⟩ := f.inlet
  have t := (f.limits g).factors (fun _ => rfl) i
  filter_upwards [departure f,f.outgoing,t.eventually (Icc_mem_nhds
    (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<2))] with n j y b
  exact exit_at (f.trip n) _ (valid (f.profile n) i) y j b l

end Rotor
end Radial

end

/-! ## The sign of the rotation parameter identifies the equal-sign sheet -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

theorem Sheet.spinning (d : Sheet P y u j σ τ q N) (i : ε^2=1)
    (r : ∀ᶠ n in atTop, Canonical (P n) ε) : σ=ε ∧ τ=ε := by
  obtain ⟨a,b,k⟩ := d.turn_signs
  obtain ⟨n,h,l⟩ := (k.and r).exists
  have s : σ=τ := sub_eq_zero.mp
    ((mul_eq_zero.mp (h.symm.trans l.primitive.2.1)).resolve_right pi_pos.ne')
  subst τ
  obtain ⟨_,_,_,_,_,_,c⟩ := d.cut
  have j := c.pitch_limit.const_mul ε
  have m : 0≤ε*(-((σ+σ)/2)*Cf/centreMass) := by
    apply ge_of_tendsto j
    filter_upwards [r] with v z
    rw [rotation,←mul_div_assoc]
    exact div_nonneg z.rotation.le (Real.rpow_nonneg (star_nonneg _) _)
  rw [←mul_div_assoc,le_div_iff₀ centreMass_pos,zero_mul] at m
  have d₀ : Cf<0 := lt_of_le_of_lt seed_inlet.negative (by norm_num)
  suffices σ=ε from ⟨this,this⟩
  rcases sq_eq_one_iff.mp a with rfl|rfl <;> rcases sq_eq_one_iff.mp i with rfl|rfl <;>
    first | rfl | linarith only [m,d₀]

end Radial

end

/-! ## A single rotating family for all large odd counts, with both orientations -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

structure Rotations (q : ℝ) where
  offset : ℕ
  profiles : ℕ → Profile
  M : ℝ
  sharp : ∀ {e : ℝ} (i : e^2=1), SharpFamily (units profiles i) e offset
  exits : ∀ {e : ℝ} (i : e^2=1), ∀ᶠ n in atTop, ExitAt (units profiles i n) M q

theorem rotations :
    ∃ q : ℝ, 0<q ∧ q<ρ ∧ 8*q≤1/10^13 ∧ Nonempty (Rotations q) := by
  obtain ⟨_,A,w,_,_,_,p,g⟩ := Spiral.parameters
  obtain ⟨m,d,y⟩ := p.family g
  obtain ⟨_,z,_⟩ := d.inlet
  obtain ⟨k,h⟩ := eventually_atTop.1 (d.crossings.and d.count)
  let l (i : ℕ) := i+k
  have e : Tendsto l atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i k) tendsto_id
  have t : LimitsAtInfinity Cf (d.profile ∘ l) := by
    rw [Cf,seed_inlet.agree z]
    exact (d.limits z).sub e
  have a : ∀ i, ((d.profile ∘ l) i).a = 1 := fun _ => rfl
  refine ⟨w/128,div_pos p.height (by norm_num),?_,?_,⟨⟨k+m,d.profile ∘ l,4*A,?_,?_⟩⟩⟩
  · unfold ρ;linarith only [p.small]
  · linarith only [p.small]
  · intro σ i
    refine ⟨?_,t.normalized a i (d.inflections.comp e),
      Normalize.transfer t a i ((Departure.sharp d).comp e)⟩
    intro n
    obtain ⟨r,s⟩ := h (l n) (Nat.le_add_left k n)
    rw [y,show l n+m=n+(k+m) by unfold l;omega] at s
    exact ⟨r.canonical i,s.canonical i,evolves _⟩
  intro σ i
  exact e.eventually (Rotor.exits d i (le_refl _))

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotor.exit_at
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotor.exits
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.spinning
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.rotations
