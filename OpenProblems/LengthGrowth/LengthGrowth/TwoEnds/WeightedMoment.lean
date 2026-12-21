import LengthGrowth.TwoEnds.FullTest

/-! # Leibniz rule for time dependent weighted integrals of a weak solution -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Weak
variable {f g p q : ℝ → ℝ → ℝ}

variable {φ ψ : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℝ}

def Identity (u v : ℝ → ℝ) :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    let F := fun t => deriv φ t * u t + φ t * v t
    Integrable F half ∧ (∫ t, F t ∂half) = 0

def avg (f : ℝ → ℝ → ℝ) (t : ℝ) := ∫ s in Ioc (0:ℝ) 1, f t s

theorem Weight.identity (k : Weight U V) (h : unweighted 1 0 f g) (a : Local f) (b : Local g) :
    Identity (avg (fun t s => U t s*f t s))
      (avg (fun t s => V t s*f t s + U t s*g t s)) := by
  intro φ hφ kφ sφ
  let P := fun t s => U t s * f t s
  let Q := fun t s => V t s * f t s + U t s * g t s
  let F := fun t s => _root_.deriv φ t * P t s + φ t * Q t s
  have p : Local P := a.mul k.value
  have q : Local Q := (a.mul k.time).add (b.mul k.value)
  have j : Local F :=
    (p.mul (g := fun t _ => _root_.deriv φ t)
      ((hφ.continuous_deriv (by simp)).comp continuous_fst)).add
      (q.mul (g := fun t _ => φ t) (hφ.continuous.comp continuous_fst))
  have r : vanish F := by
    intro ψ hψ sψ
    obtain ⟨z,e⟩ := k.probe hφ kφ sφ hψ sψ
    obtain ⟨_,hi,hz⟩ := h z
    have g₁ : (fun t => ∫ s in Ioc (0:ℝ) 1, ψ s * F t s) =ᵐ[half]
        fun t => ∫ s in Ioc 0 (lengthAt 1 0 t),
          (z.dt t s).re * f t s + (z.f (t,s)).re * g t s := by
      filter_upwards [half_pos] with t ht
      rw [show lengthAt 1 0 t = 1 by simp [lengthAt]]
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        dsimp only
        rw [(e t ht s).1,(e t ht s).2]
        unfold F P Q
        ring
    exact ⟨hi.congr g₁.symm,(integral_congr_ae g₁).trans hz⟩
  obtain ⟨T,hT⟩ := kφ.isCompact.bddAbove
  have d (t : ℝ) (ht : T < t) (s : ℝ) : F t s = 0 := by
    have o : t ∉ tsupport φ := fun m => ht.not_ge (hT m)
    have u : t ∉ tsupport (_root_.deriv φ) := fun m => o (tsupport_deriv_subset m)
    simp [F,image_eq_zero_of_notMem_tsupport o,image_eq_zero_of_notMem_tsupport u]
  have m (t : ℝ) : (∫ s in Ioc (0:ℝ) 1, F t s) =
      _root_.deriv φ t * avg P t + φ t * avg Q t := by
    unfold F avg
    rw [integral_add ((p.slice t).const_mul _) ((q.slice t).const_mul _),
      integral_const_mul,integral_const_mul]
  simpa only [m] using r.limit j d

end Weak
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Weak.Weight.identity
