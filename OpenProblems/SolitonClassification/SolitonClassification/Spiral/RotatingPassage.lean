import SolitonClassification.Spiral.RotatingCone

/-! # Two-sided control and transverse departure on a long interval -/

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

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

theorem reserve_mono (p : 1000≤L) (e : L≤R)
    (n : ∀ t ∈ Icc L R, (jet x t).Within) :
    reserve (jet x L) b (slow L) ≤ reserve (jet x R) b (slow R) := by
  apply Ray.rises (f := fun t => reserve (jet x t) b (slow t)) e
  intro t ht
  have k := p.trans ht.1
  have g : 0<t := by linarith
  refine ⟨_,(jet_rates x g).dReserve g,mul_nonneg (by unfold rate; positivity) ?_⟩
  exact le_trans (by linarith only [(jet x t).E0]) (reserve_bound ((n t ht).local_at k) b)

theorem cost_small (p : 1000≤L) (v : |b|≤q/1000) :
    100*b^2*slow L ≤ q^2/10000 ∧ (b*slow L)^2 ≤ q^2/10^6 := by
  have w := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at w
  have k : 1≤L := by linarith
  have h : slow L ≤ 1 := by
    unfold slow
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ k
  have g := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold slow; positivity : 0≤slow L) h 2) (sq_nonneg b)
  constructor <;> linarith only [g,w,y]

theorem full_bound (p : 1000≤L) (e : L≤R) (v : |b|≤q/1000)
    (n : ∀ t ∈ Icc L R, (jet x t).Within) :
    (jet x R).W ≤ (jet x L).W + 2*(jet x R).A + q^2/10000 := by
  have h := reserve_mono p e n
  have r : 0<R := by linarith
  have z : 0≤100*b^2*slow R := by unfold slow; positivity
  unfold reserve at h
  linarith only [h,(jet x L).account,(jet x R).account,(jet x L).A0,z,(cost_small p v).1]

end

/-! ## Uniform control and transversality along the rotating strip -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

/-- Only the sum of the three cyclic coordinates is constrained on the interval. -/
structure Strip (x : PeriodicSupportProfile 1 b 0) (L R q : ℝ) : Prop where
  start : 1000 ≤ L
  order : L ≤ R
  positive : 0 < q
  size : q ≤ 1/10^12
  initial : (jet x L).W ≤ q^2/10^6
  speed : |b| ≤ q/1000
  stay : ∀ s ∈ Icc L R, |(jet x s).u| ≤ 2*q

namespace Strip

variable (o : Strip x L R q)

include o

theorem restrict {r : ℝ} (i : r ∈ Icc L R) : Strip x L r q :=
  ⟨o.start,i.1,o.positive,o.size,o.initial,o.speed,fun t ht => o.stay t ⟨ht.1,ht.2.trans i.2⟩⟩

theorem A_bound {r : ℝ} (i : r ∈ Icc L R) : (jet x r).A ≤ 4*q^2 := by
  have w := pow_le_pow_left₀ (abs_nonneg _) (o.stay r i) 2
  rw [sq_abs] at w
  unfold Ray.Jet.A
  linarith only [w]

theorem within : ∀ r ∈ Icc L R, (jet x r).Within := by
  have p := o.start
  have b : 9*q^2 < (1/10^9)^2 := by
    linarith only [pow_le_pow_left₀ o.positive.le o.size 2]
  have c : ContinuousOn (fun r => (jet x r).W) (Icc L R) := by
    intro r hr
    have j := jet_rates x (by linarith [hr.1] : 0 < r)
    exact ((j.dA.add j.dZ).add j.dD).continuousAt.continuousWithinAt
  have close := Ray.fence c (show (jet x L).W < (1/10^9)^2 by
    linarith only [o.initial,b,sq_nonneg q]) (by
      intro t ht e
      linarith only [full_bound (x := x) p ht.1 o.speed e,o.initial,o.A_bound ht,b,sq_nonneg q])
  exact fun r hr => (close r hr).le

theorem bound {r : ℝ} (i : r ∈ Icc L R) : (jet x r).W ≤ 9*q^2 := by
  linarith only [full_bound o.start i.1 o.speed (o.restrict i).within,o.initial,
    o.A_bound i,sq_nonneg q]

theorem region {r : ℝ} (i : r ∈ Icc L R) : (jet x r).Local (slow r) :=
  (o.within r i).local_at (o.start.trans i.1)

theorem out (hit : |(jet x R).u| = 2*q) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => (jet x t).u ^ 2) d R := by
  have i := right_mem_Icc.mpr o.order
  have p : 0 < R := by linarith [o.start,o.order]
  have v : (jet x R).A = 4*q^2 := by
    unfold Ray.Jet.A
    rw [← sq_abs,hit]
    ring
  have n := o.positive
  have k := (jet x R).EW.trans (o.bound i)
  have a : 0< up (jet x R) b (slow R) := by
    linarith only [k,v,up_bound (o.region i) b,(cost_small (o.start.trans o.order) o.speed).2,
      sq_pos_of_pos n]
  exact ⟨_,mul_pos (by unfold rate; positivity) a,(jet_rates x p).dA⟩

end Strip

end

/-! ## Two exponential estimates with a pointwise cost of rotation -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

namespace Strip
variable (o : Strip x L R q)
include o

theorem backward (i : r ∈ Icc L R) :
    ahead (jet x r) b (slow r) ≤ ahead (jet x R) b (slow R)*fade r R^2 := by
  have f := Ray.rises (f := fun t => ahead (jet x t) b (slow t)*fade r t^2) i.2 (by
    intro t ht
    have g : 0<t := by linarith [o.start,i.1,ht.1]
    have y := jet_rates x g
    refine ⟨_,(y.dAhead g).mul ((Ray.fade_right r t).pow 2),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,rate]
    have i := mul_le_mul_of_nonneg_right (ahead_bound (o.region
      (show t ∈ Icc L R from ⟨i.1.trans ht.1,ht.2⟩)) b)
      (by positivity : 0 ≤ 3*t^3*fade r t^2)
    linarith only [i])
  simpa using f

theorem forward : behind (jet x R) b (slow R) ≤ behind (jet x L) b (slow L)*fade L R^2 := by
  have f := Ray.falls (f := fun t => behind (jet x t) b (slow t)*fade t R^2) o.order (by
    intro t ht
    have g : 0<t := by linarith [o.start,ht.1]
    have y := jet_rates x g
    refine ⟨_,(y.dBehind g).mul ((Ray.fade_left t R).pow 2),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,rate]
    have i := mul_le_mul_of_nonneg_right (behind_bound (o.region ht) b)
      (by positivity : 0 ≤ 3*t^3*fade t R^2)
    linarith only [i])
  simpa using f

theorem P_at (i : r ∈ Icc L R) :
    (jet x r).P ≤ 9*q^2*fade r R^2 + 256*(b*slow r)^2 := by
  have f := o.backward i
  have u := (jet x R).PE.trans ((jet x R).EW.trans (o.bound (right_mem_Icc.mpr o.order)))
  have w : ahead (jet x R) b (slow R) ≤ 9*q^2 := by
    unfold ahead
    linarith only [u,sq_nonneg (b*slow R)]
  unfold ahead at *
  linarith only [f,mul_le_mul_of_nonneg_right w (sq_nonneg (fade r R))]

theorem J_at (i : r ∈ Icc L R) :
    (jet x r).J ≤ (jet x L).W*fade L r^2 + 256*(b*slow r)^2 := by
  have f := (o.restrict i).forward
  have w : behind (jet x L) b (slow L) ≤ (jet x L).W := by
    unfold behind
    linarith only [(jet x L).JE,(jet x L).EW,sq_nonneg (b*slow L)]
  unfold behind at *
  linarith only [f,mul_le_mul_of_nonneg_right w (sq_nonneg (fade L r))]

theorem energy (i : r ∈ Icc L R) :
    (jet x r).E ≤ 18*q^2*fade r R^2 + 2*(jet x L).W*fade L r^2 + 1024*(b*slow r)^2 := by
  linarith only [(jet x r).pair,o.P_at i,o.J_at i]

end Strip

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.full_bound
#print axioms ClosedSimilarity.Limits.Spiral.Strip.within
#print axioms ClosedSimilarity.Limits.Spiral.Strip.bound
#print axioms ClosedSimilarity.Limits.Spiral.Strip.out
#print axioms ClosedSimilarity.Limits.Spiral.Strip.backward
#print axioms ClosedSimilarity.Limits.Spiral.Strip.forward
#print axioms ClosedSimilarity.Limits.Spiral.Strip.energy
