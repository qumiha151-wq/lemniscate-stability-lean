import SolitonClassification.Spiral.MonotoneProjection

/-! # Exactly two center visits and a primitive period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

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

theorem limit_line {ε : ℝ} (p : ε ≤ 1/2)
    (i : s ∈ Icc (0:ℝ) rightTime) (j : t ∈ Icc (0:ℝ) rightTime)
    (f : ∀ u ∈ Icc (0:ℝ) rightTime, ‖(↑(1-γ*u):ℂ)-w.motion.Y u‖ < ε)
    (z : w.motion.Y s=0) (e : w.motion.Y t=0) (l : r ∈ Icc s t) :
    r ∈ times ∧ ‖w.motion.Y r‖ < 2*ε := by
  have h := f s i
  have k := f t j
  rw [z,sub_zero,Complex.norm_real,Real.norm_eq_abs] at h
  rw [e,sub_zero,Complex.norm_real,Real.norm_eq_abs] at k
  have x := mul_le_mul_of_nonneg_left l.1 γ_pos.le
  have y := mul_le_mul_of_nonneg_left l.2 γ_pos.le
  refine ⟨⟨?_,l.2.trans j.2⟩,?_⟩
  · apply le_of_mul_le_mul_left _ γ_pos
    linarith only [Ray.left_value,(abs_lt.mp h).2,p,x]
  have b := f r ⟨i.1.trans l.1,l.2.trans j.2⟩
  rw [norm_sub_rev] at b
  have v : ‖(↑(1-γ*r):ℂ)‖ < ε := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp k).1,y],by linarith only [(abs_lt.mp h).2,x]⟩
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add b v).trans_eq (two_mul _).symm)

theorem Far.unique_center (e : Far z B) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0:ℝ) rightTime, ∀ t ∈ Icc (0:ℝ) rightTime, s<t →
      (z n).motion.Y s=0 → (z n).motion.Y t=0 → False := by
  obtain ⟨c,p,l⟩ := e.lower_on (S:=times) isCompact_Icc (fun _ i => inside i) ⟨_,center_mem⟩
  let ε := min (1/2) (√c/8)
  have y : 0<ε := by unfold ε; positivity
  have h : 8*(2*ε)^2<c := by
    have m : ε ≤ √c/8 := min_le_right _ _
    nlinarith only [pow_le_pow_left₀ y.le m 2,Real.sq_sqrt p.le,p]
  filter_upwards [l,Metric.tendstoUniformlyOn_iff.mp e.pair_uniform _ y] with n d g
  have f (u) (j : u ∈ Icc (0:ℝ) rightTime) :
      ‖(↑(1-γ*u):ℂ)-(z n).motion.Y u‖ < ε := by
    have m := g u ⟨j.1,j.2.trans right_end.le⟩
    rw [Prod.dist_eq] at m
    rw [← dist_eq_norm]
    exact (max_lt_iff.mp m).1
  intro s i t j r a b
  refine (z n).local_injective r (fun u v => ?_) a b
  obtain ⟨k,m⟩ := limit_line (min_le_left _ _) i j f a b v
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) m.le 2) (by norm_num)) (h.trans_le (d _ k))

end

/-! ## Exactly two visits to the center on the full primitive period -/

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

def Trip.First (h : Trip L A q K a b n) :=
  ∀ s ∈ Ioo (0:ℝ) h.duration, vec h.arc.x s ≠ 0

theorem Arc.origin (w : Arc L A q K) (h : vec w.x (w.time t)=0) :
    w.motion.Y t = 0 := by
  change vec w.x (w.time t)/(w.R:ℂ)^3=0
  rw [h,zero_div]

theorem Trip.first (h : Trip L A q K a b n)
    (i : ∀ s ∈ Ioc (0:ℝ) (h.arc.R^3), vec h.arc.x s ≠ 0)
    (j : ∀ s ∈ Icc (0:ℝ) rightTime, ∀ t ∈ Icc (0:ℝ) rightTime, s<t →
      h.arc.motion.Y s=0 → h.arc.motion.Y t=0 → False) :
    h.First := by
  intro s p e
  rcases le_or_gt s (h.arc.R^3) with m|m
  · exact i s ⟨p.1,m⟩ e
  have v := pow_pos h.arc.pos 3
  let r := s/h.arc.R^3-1
  have a : 0≤r := sub_nonneg.mpr ((one_le_div v).mpr m.le)
  have b : r < h.t := by
    rw [show r=s/h.arc.R^3-1 from rfl,sub_lt_iff_lt_add,div_lt_iff₀ v,add_comm,mul_comm]
    exact p.2
  have k : h.arc.time r = s := by
    unfold Arc.time r
    rw [add_sub_cancel,mul_div_cancel₀ _ v.ne']
  exact j r ⟨a,b.le.trans h.window.2⟩ h.t h.inside b
    (h.arc.origin (k.symm ▸ e)) (h.arc.origin h.half.finish.vec_eq)

theorem Family.first (d : Family L A q K a b) :
    ∀ᶠ n in atTop, (d.trip n).First := by
  obtain ⟨_,g,_⟩ := d.inlet
  have e := d.far g
  filter_upwards [e.misses,e.unique_center] with n i j
  exact (d.trip n).first i j

/-- The full preimage of the center on one half-open period. -/
def Twice (w : Profile) :=
  ∀ s ∈ Ico (0:ℝ) w.c.period, w.X s=0 ↔ s=0 ∨ s=w.c.period/2

namespace Trip.First
variable {h : Trip L A q K a b n} (f : h.First)
include f

theorem primitive : PrimitiveZero h.profile :=
  h.half.primitive (Or.inr rfl) (fun s i r => f s i r.vec_eq)

theorem twice : Twice h.profile := by
  intro s i
  rw [h.period,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),h.position]
  constructor
  · intro e
    have l : s < 2*h.duration := i.2
    rcases i.1.eq_or_lt with k|k
    · exact Or.inl k.symm
    rcases lt_trichotomy s h.duration with j|j|j
    · exact False.elim (f s ⟨k,j⟩ e)
    · exact Or.inr j
    exfalso
    apply f (2*h.duration-s) ⟨by linarith only [l],by linarith only [j]⟩
    rw [duration,vec_zero]
    obtain ⟨u,v⟩ := (vec_zero _ _).mp e
    rw [(h.half.finish.symmetry s).2.2.1,(h.half.finish.symmetry s).2.2.2,u,v,neg_zero]
    exact ⟨rfl,rfl⟩
  · rintro (rfl|rfl)
    · exact h.half.start.vec_eq
    · exact h.half.finish.vec_eq

end Trip.First

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Far.unique_center
#print axioms ClosedSimilarity.Limits.Spiral.Family.first
#print axioms ClosedSimilarity.Limits.Spiral.Trip.First.primitive
#print axioms ClosedSimilarity.Limits.Spiral.Trip.First.twice
