import SolitonClassification.NearMinimum.IntrinsicOrigin

/-! # Invariance of the wave count under similarities and change of orientation -/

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
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
namespace Intrinsic
open ClosedSimilarity.Limits.Selected.Family.Mirror (Change MapsImage sense lifted companion)

theorem Aligned.cut (h : Aligned p z δ x y₀ r) (i : |δ|=1)
    (c : Cut z y₀ e q R) : Cut p x (r*e) q R := by
  have a (t : ℝ) : |coord (scaled z y₀ e t)|=|coord (scaled p x (r*e) t)| := by
    rw [h.2,abs_mul,i,one_mul]
  exact ⟨c.pos,(a R).symm.trans c.at_end,fun t j => (a t).symm.trans_lt (c.prior t j)⟩

theorem Aligned.zero (h : Aligned p z δ x y₀ r) (i : δ≠0) (j : r≠0) (t : ℝ) :
    z.c.k t=0 ↔ p.c.k (x+r*(t-y₀))=0 := by
  have k := h.1 (t-y₀)
  rw [add_sub_cancel] at k
  rw [k]
  simp [i,j]

theorem straight (a : Aligned p z δ x y₀ 1) (b : δ≠0)
    (h : p.c.period=z.c.period) :
    (waveZeros z y₀ s t).ncard=(waveZeros p x s t).ncard := by
  have f (u : ℝ) : u∈waveZeros z y₀ s t ↔ x+(u-y₀)∈waveZeros p x s t := by
    simp only [waveZeros,mem_inter_iff,mem_Ioo,mem_ofPred_eq,h,a.zero b one_ne_zero,one_mul]
    exact and_congr (and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)) Iff.rfl
  apply Set.BijOn.ncard_eq (f:=fun u => x+(u-y₀))
  refine ⟨fun u i => (f u).mp i,fun u _ v _ h => by linarith,?_⟩
  intro u i
  refine ⟨y₀+(u-x),(f _).mpr ?_,by ring⟩
  rwa [show x+(y₀+(u-x)-y₀)=u by ring]

theorem reversed (a : Aligned p z δ x y₀ (-1)) (b : δ≠0)
    (h : p.c.period=z.c.period) :
    (waveZeros z y₀ s t).ncard=(waveZeros p x t s).ncard := by
  have f (u : ℝ) : u∈waveZeros z y₀ s t ↔ x-(u-y₀)-p.c.period∈waveZeros p x t s := by
    have k := a.zero b (neg_ne_zero.mpr one_ne_zero) u
    rw [neg_one_mul,←sub_eq_add_neg,←p.c.periodic_k.sub_eq] at k
    simp only [waveZeros,mem_inter_iff,mem_Ioo,mem_ofPred_eq,k]
    rw [and_comm (a:=y₀+s-z.c.period<u)]
    exact and_congr (and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)) Iff.rfl
  apply Set.BijOn.ncard_eq (f:=fun u => x-(u-y₀)-p.c.period)
  refine ⟨fun u i => (f u).mp i,fun u _ v _ a => by linarith,?_⟩
  intro u i
  refine ⟨y₀+(x-u)-p.c.period,(f _).mpr ?_,by ring⟩
  rwa [show x-(y₀+(x-u)-p.c.period-y₀)-p.c.period=u by ring]

end Intrinsic
end Radial

end

/-! ## Equality of primitive periods under a lifted unit speed similarity -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
namespace Intrinsic
open ClosedSimilarity.Limits.Selected.Family.Mirror (Change MapsImage sense lifted companion)

open ShapeMoments.Shooting

theorem periods {j : Bool} {u b : ℂ} (f : u≠0) (a : |r|=1)
    (g : z.X=(sim j u b ∘ p.X) ∘ label s r)
    (m : LeastPeriod p) (n : LeastPeriod z) : p.c.period=z.c.period := by
  have d (t : ℝ) : z.X t=sim j u b (p.X (s+r*t)) := congrFun g t
  have k {t : ℝ} (h : Function.Periodic p.X t) : Function.Periodic p.X (r*t) := by
    rcases eq_or_eq_neg_of_abs_eq a with e|e
    · rwa [e,one_mul]
    rw [e,neg_one_mul]
    exact h.neg
  have l {t : ℝ} (h : Function.Periodic z.X t) : Function.Periodic z.X (r*t) := by
    rcases eq_or_eq_neg_of_abs_eq a with e|e
    · rwa [e,one_mul]
    rw [e,neg_one_mul]
    exact h.neg
  refine le_antisymm (m _ z.c.period_pos ?_) (n _ p.c.period_pos ?_)
  · intro t
    have v := l (t:=z.c.period) z.c.lowBendingCurve.curve_periodic (r*(t-s))
    have e : r^2=1 := sq_eq_one_iff.mpr (eq_or_eq_neg_of_abs_eq a)
    rw [d,d,show s+r*(r*(t-s)+r*z.c.period)=t+z.c.period by
      linear_combination (t-s+z.c.period)*e,
      show s+r*(r*(t-s))=t by linear_combination (t-s)*e] at v
    exact similarity_inj f v
  intro t
  rw [d,d,mul_add,←add_assoc,k (t:=p.c.period) p.c.lowBendingCurve.curve_periodic]

end Intrinsic
end Radial

end

/-! ## The count on the oscillating interval depends only on the image class -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f z₀ : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {z : Profile} {δ r l y₀ s' t' : ℝ} {m : ℕ}
namespace Intrinsic
open ClosedSimilarity.Limits.Selected.Family.Mirror (Change MapsImage sense lifted companion)

structure Ready (p : Profile) : Prop where
  unit : p.a^2+p.b^2=1
  least : LeastPeriod p
  origin : Unique p

def Similar (p z : Profile) := ∃ j u b, MapsImage p z j u b

theorem invariant {σ' τ' : ℝ} (i : Ready p) (k : Ready z)
    (c : Code p q σ τ n) (d : Code z q σ' τ' m)
    (h : Similar p z) : n=m := by
  obtain ⟨j,u,b,f⟩ := h
  obtain ⟨s,r,_,g,v⟩ := lifted f
  have a := unit_scale v i.unit k.unit
  have e := periods f.1 a g i.least k.least
  obtain ⟨x,l,w,c⟩ := c
  obtain ⟨y,l',w',d⟩ := d
  have H := align v a i.origin k.origin c.mark d.mark
  have o : |sense j|=1 := by rcases v.sign with h|h <;> simp [h]
  have r₀ : sense j≠0 := abs_pos.mp (o.symm ▸ zero_lt_one)
  have L := H.cut o d.first
  have W := H.cut o d.last
  rw [←c.count,←d.count]
  rcases eq_or_eq_neg_of_abs_eq a with rfl|rfl
  · rw [one_mul] at L W
    rw [c.first.unique L,c.last.unique W]
    exact (straight H r₀ e).symm
  rw [neg_one_mul,neg_neg] at W
  rw [mul_one] at L
  rw [c.first.unique W,c.last.unique L]
  exact (reversed H r₀ e).symm

end Intrinsic
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.straight
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.reversed
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.periods
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Intrinsic.invariant
