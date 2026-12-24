import SolitonClassification.Spiral.IncomingOrbit

/-! # Uniqueness by separation of nearby incoming trajectories -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

def diffJet (p v : Vector4) : Jet :=
  ⟨p 0-v 0,p 1-v 1,v 2-p 2,p 3-v 3⟩

def cubicError (p v : Vector4) := -(p 0^3-v 0^3)/2
def axialError (p v : Vector4) := p 0*(p 3-1)-v 0*(v 3-1)

def compareJet (p v : Vector4) (t : ℝ) := diffJet (ice p t) (ice v t)

structure PairRates (y : ℝ → Jet) (t f g : ℝ) : Prop where
  da : HasDerivAt (fun s => (y s).a) (y t).b t
  db : HasDerivAt (fun s => (y s).b) ((y t).c+f) t
  dc : HasDerivAt (fun s => (y s).c) ((y t).a+g) t

theorem pair_rates (p v : Vector4) (t : ℝ) :
    PairRates (compareJet p v) t (cubicError (ice p t) (ice v t))
      (axialError (ice p t) (ice v t)) := by
  refine ⟨(ice_k p t).sub (ice_k v t),?_,?_⟩
  · apply ((ice_v p t).sub (ice_v v t)).congr_deriv
    simp only [compareJet,diffJet,cubicError]
    ring
  · apply ((ice_p v t).sub (ice_p p t)).congr_deriv
    simp only [compareJet,diffJet,axialError]
    ring

def separation (y : Jet) := y.A-3*y.Z
def gain (y : Jet) (f g : ℝ) :=
  2*y.A+3*y.Z + 2*(4*y.u-9*y.b)*f + 2*(4*y.u-9*y.c)*g

theorem PairRates.d_sep {y : ℝ → Jet} {f g : ℝ} (p : PairRates y t f g) :
    HasDerivAt (fun s => separation (y s)) (gain (y t) f g) t := by
  have a := ((p.da.add p.db).add p.dc).pow 2
  have b := (((p.da.sub p.db).pow 2).add ((p.db.sub p.dc).pow 2)).add ((p.dc.sub p.da).pow 2)
  apply (a.sub (b.const_mul 3)).congr_deriv
  simp [gain,Ray.Jet.A,Ray.Jet.Z,Ray.Jet.u]
  ring

end

/-! ## Small coefficient bounds, using the unit constraint for the fourth coordinate -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

namespace Calm
variable (e : Calm p)
include e

theorem cubic (h : Calm v) (n : t≤0) :
    cubicError (ice p t) (ice v t)^2 ≤ (compareJet p v t).E/10^10 := by
  have m (x : ℝ) (w : |x| ≤ 1/10^8) : x^2 ≤ (1/10^8)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) w 2
  let a := ice p t 0
  let b := ice v t 0
  have u : a^2 ≤ (1/10^8)^2 := m a (e.bounds n).1
  have w : b^2 ≤ (1/10^8)^2 := m b (h.bounds n).1
  have z : |(a^2+a*b+b^2)/2| ≤ 1/10^5 := by
    rw [abs_le]
    constructor <;> linarith only [u,w,sq_nonneg (a-b),sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  have i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) z 2)
    (sq_nonneg (compareJet p v t).a)
  rw [sq_abs] at i
  rw [show cubicError (ice p t) (ice v t) =
    -(compareJet p v t).a*((a^2+a*b+b^2)/2) by
      simp only [cubicError,compareJet,diffJet,a,b]; ring,mul_pow,neg_sq]
  linarith only [i,(compareJet p v t).parts.1]

theorem axial (h : Calm v) (n : t≤0) :
    axialError (ice p t) (ice v t)^2 ≤ (compareJet p v t).E/10^10 := by
  let y := compareJet p v t
  have d : |y.d| ≤ |y.c| := by
    change |ice p t 3-ice v t 3| ≤ |ice v t 2-ice p t 2|
    rw [abs_sub_comm (ice v t 2)]
    exact e.difference h n
  have a := mul_le_mul_of_nonneg_left (e.bounds n).2.2.2 (abs_nonneg y.a)
  have b := mul_le_mul (h.bounds n).1 d (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at a b
  have u := pow_le_pow_left₀ (abs_nonneg _) a 2
  have w := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,mul_pow |y.a| _,sq_abs] at u
  rw [sq_abs,mul_pow (1/10^8:ℝ) _,sq_abs] at w
  rw [show axialError (ice p t) (ice v t) =
    y.a*(ice p t 3-1)+ice v t 0*y.d by
      simp only [axialError,y,compareJet,diffJet];ring]
  change _ ≤ y.E/10^10
  linarith only [u,w,y.parts.1,y.parts.2.2,y.E0,
    sq_nonneg (y.a*(ice p t 3-1)-ice v t 0*y.d)]

end Calm

end

/-! ## Monotonic separation from the infinite past -/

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

theorem gain_lower (y : Jet) {f g : ℝ} (a : f^2 ≤ y.E/10^10) (b : g^2 ≤ y.E/10^10) :
    y.E ≤ gain y f g := by
  have k {r h : ℝ} (i : r^2≤y.E) (e : h^2≤y.E/10^10) :
      -(y.E/2) ≤ 2*(4*y.u-9*r)*h := by
    have u : y.u^2≤y.E := y.AE
    linarith only [i,u,e,y.E0,sq_nonneg (4*y.u+9*r),sq_nonneg (4*y.u-9*r+1000*h)]
  unfold gain
  linarith only [k y.parts.2.1 a,k y.parts.2.2 b,y.Z0,show y.E=y.A+y.Z from rfl]

namespace Calm
variable (e : Calm p) (h : Calm v)
include e h

theorem rise (i : s≤t) (n : t≤0) :
    separation (compareJet p v s) ≤ separation (compareJet p v t) := by
  apply Ray.rises (f := fun r => separation (compareJet p v r)) i
  intro r hr
  have q := hr.2.trans n
  exact ⟨_,(pair_rates p v r).d_sep,(compareJet p v r).E0.trans
    (gain_lower _ (e.cubic h q) (e.axial h q))⟩

theorem cone (n : t≤0) : 3*(compareJet p v t).Z ≤ (compareJet p v t).A := by
  have k : Continuous (fun z : Vector4 × Vector4 => separation (diffJet z.1 z.2)) := by
    simp only [separation,diffJet,Ray.Jet.A,Ray.Jet.Z,Ray.Jet.u]
    fun_prop
  have f : Tendsto (fun r => separation (compareJet p v r)) atBot (𝓝 0) := by
    have a := (k.tendsto _).comp (e.back.prodMk_nhds h.back)
    rw [show (0:ℝ)=separation (diffJet axis axis) by simp [separation,diffJet,
      Ray.Jet.A,Ray.Jet.u,Ray.Jet.Z]]
    exact a
  exact sub_nonneg.mp (le_of_tendsto f ((eventually_le_atBot t).mono fun _ a => e.rise h a n))

end Calm

end

/-! ## A single small incoming orbit on the prescribed section -/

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

theorem Calm.resolve (e : Calm p) (h : Calm v) (n : t≤0)
    (j : (originJet (ice p t)).u = (originJet (ice v t)).u) : p=v := by
  let y := compareJet p v t
  have a : y.u=0 := by
    simp only [y,compareJet,diffJet,originJet,Ray.Jet.u] at j ⊢
    linarith only [j]
  have m : y.E ≤ 0 := by
    have k : 3*y.Z ≤ y.A := e.cone h n
    have g : y.A=0 := by unfold Ray.Jet.A;rw [a];norm_num
    unfold Ray.Jet.E
    linarith only [g,k]
  have z {d : ℝ} (w : d^2 ≤ y.E) : d=0 := by nlinarith only [m,w]
  have i := sub_eq_zero.mp (z y.parts.1)
  have l := sub_eq_zero.mp (z y.parts.2.1)
  have f := sub_eq_zero.mp (z y.parts.2.2)
  have r := e.difference h n
  change ice v t 2=ice p t 2 at f
  rw [f,sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at r
  have b : ice p t=ice v t := by
    funext j
    fin_cases j
    · exact i
    · exact l
    · exact f.symm
    · exact r
  have w (v : Vector4) : v=travel 0 0 (ice v t) (-t) := by
    simpa using shift (travel_d 0 0 v) t (-t)
  exact (w p).trans ((congrArg (fun u => travel 0 0 u (-t)) b).trans (w v).symm)

theorem Inlet.unique (e : Inlet q p) (h : Inlet q v) : p=v :=
  e.toCalm.resolve h.toCalm le_rfl (e.section_value.trans h.section_value.symm)

theorem Inlet.positive (e : Inlet q p) (n : t≤0) : 0<(originJet (ice p t)).u := by
  have m : Continuous (fun s => (originJet (ice p s)).u) := by
    have g : Continuous (ice p) := continuous_iff_continuousAt.mpr
      fun s => (travel_d 0 0 p s).continuousAt
    simp only [originJet,Ray.Jet.u]
    fun_prop
  by_contra! j
  obtain ⟨s,i,k⟩ := intermediate_value_Icc n m.continuousOn
    ⟨j,show 0≤(originJet (ice p 0)).u by rw [e.section_value]; exact e.pos.le⟩
  have r := e.toCalm.resolve axis_calm i.2 (k.trans (by
    rw [axis_eq]
    simp [originJet,Ray.Jet.u,axis]))
  have v := e.section_value
  rw [r,axis_eq] at v
  simp [originJet,Ray.Jet.u,axis] at v
  exact e.pos.ne v

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.pair_rates
#print axioms ClosedSimilarity.Limits.Spiral.PairRates.d_sep
#print axioms ClosedSimilarity.Limits.Spiral.Calm.cubic
#print axioms ClosedSimilarity.Limits.Spiral.Calm.axial
#print axioms ClosedSimilarity.Limits.Spiral.gain_lower
#print axioms ClosedSimilarity.Limits.Spiral.Calm.cone
#print axioms ClosedSimilarity.Limits.Spiral.Calm.resolve
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.unique
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.positive
