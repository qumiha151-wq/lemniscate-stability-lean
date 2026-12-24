import SolitonClassification.Spiral.InfiniteFamily

/-! # Counting the return by one-sided transversality at each level -/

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

/-- A single barrier can only be crossed upwards, even if the derivative
away from that level changes sign. -/
theorem pass_level {f : ℝ → ℝ} {m : ℝ}
    (c : ContinuousOn f (Icc s t))
    (d : ∀ x ∈ Icc s t, f x=m → ∃ v, 0<v ∧ HasDerivAt f v x)
    (h : s<t) (p : m≤f s) : m<f t := by
  obtain ⟨a,i,j,y⟩ : ∃ a, s≤a ∧ a<t ∧ m<f a := by
    rcases p.eq_or_lt with z|z
    · obtain ⟨v,u,e⟩ := d s (left_mem_Icc.mpr h.le) z.symm
      have r := (hasDerivAt_iff_tendsto_slope_left_right.mp e).2.eventually_const_lt u
      obtain ⟨a,g,k,l⟩ := ((show ∀ᶠ x in 𝓝[>] s, s<x from self_mem_nhdsWithin).and
        (((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).and r)).exists
      rw [slope_def_field,←z] at l
      exact ⟨a,g.le,k,sub_pos.mp (((div_pos_iff.mp l).resolve_right (fun w => (sub_pos.mpr g).not_ge w.2.le)).1)⟩
    · exact ⟨s,le_rfl,h,z⟩
  by_contra! q
  let E := {x ∈ Icc a t | f x=m}
  have g : ContinuousOn f (Icc a t) := c.mono (Icc_subset_Icc_left i)
  have k : IsCompact E := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq g continuousOn_const) (fun _ l => l.1)
  obtain ⟨w,r,e⟩ := intermediate_value_Icc' j.le g (show m ∈ Icc (f t) (f a) from ⟨q,y.le⟩)
  obtain ⟨x,z,b⟩ := k.exists_isMinOn (show E.Nonempty from ⟨w,r,e⟩) continuous_id.continuousOn
  have l : a<x := z.1.1.lt_of_ne (by intro h; exact y.ne' (h.symm ▸ z.2))
  obtain ⟨v,u,hv⟩ := d x ⟨i.trans z.1.1,z.1.2⟩ z.2
  have u₀ := (hasDerivAt_iff_tendsto_slope_left_right.mp hv).1.eventually_const_lt u
  obtain ⟨r,m₁,m₂,m₃⟩ := (((lt_mem_nhds l).filter_mono nhdsWithin_le_nhds).and
    ((show ∀ᶠ y in 𝓝[<] x, y<x from self_mem_nhdsWithin).and u₀)).exists
  rw [slope_def_field,z.2] at m₃
  have neg : f r<m := by
    rcases div_pos_iff.mp m₃ with w|w
    · exact False.elim ((sub_neg.mpr m₂).not_ge w.2.le)
    · exact sub_neg.mp w.1
  have sub : Icc a r ⊆ Icc a t := Icc_subset_Icc_right (m₂.le.trans z.1.2)
  obtain ⟨b₀,h₀,i₀⟩ := intermediate_value_Icc' m₁.le (g.mono sub)
    (show m ∈ Icc (f r) (f a) from ⟨neg.le,y.le⟩)
  exact (h₀.2.trans_lt m₂).not_ge (b (show b₀∈E from ⟨sub h₀,i₀⟩))

end

/-! ## Initial branch and transversality of every zero level on the return -/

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

open BernoulliGeometry (arc arc_zero arc_strictMono)
def level (m : ℤ) : ℝ := m*(cycle/2)

theorem level_strict : StrictMono level := by
  intro i j h
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (_root_.half_pos cycle_pos)

theorem level_goal (n : ℕ) : goal n = level ((n:ℤ)+1) := by
  unfold goal level
  push_cast
  rfl

namespace Clear
variable (c : Clear w T)
include c

theorem start : level 0 < w.phase 0 ∧ w.phase 0 < level 1 := by
  have h : w.phase 0 = Ray.ovalStart (w.motion.K 0/Ray.rootAt w.cut (w.motion.w 0)) := by
    rw [Arc.phase,Ray.liftPhase,intervalIntegral.integral_same,add_zero]
  have j : 0 < Ray.rootAt w.cut (w.motion.w 0) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (lt_of_lt_of_le w.cut_pos (le_max_left _ _)))
  have e := div_pos c.k j
  have x := arc_shift_pi 0
  rw [zero_add,arc_zero,zero_add] at x
  rw [h]
  constructor
  · rw [level,Int.cast_zero,zero_mul,Ray.ovalStart]
    apply lt_of_eq_of_lt arc_zero.symm
    exact arc_strictMono (Real.arcsin_pos.mpr (mul_pos e (by positivity)))
  · rw [level,Int.cast_one,one_mul,←x]
    exact (Ray.start_bound _).2.trans_lt (arc_strictMono (by linarith only [Real.pi_pos] :
      π/2<π))

theorem rising {m : ℤ} (i : t ∈ Icc (0:ℝ) T) (e : w.phase t = level m) :
    0 < w.motion.clock t := by
  have a : w.motion.m t=0 := (c.identify i).1.symm.trans ((M_zero_iff _).mpr ⟨m,e⟩)
  rw [Motion.clock,a,zero_mul,zero_div,sub_zero]
  exact _root_.half_pos (mul_pos w.motion.hp (w.motion.r_pos (c.pos i)))

theorem after {m : ℤ} (u : 0≤s) (v : t≤T) (j : s<t) (e : level m ≤ w.phase s) :
    level m < w.phase t := by
  have l : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc u v
  refine pass_level (fun x h => (c.derivative (l h)).continuousAt.continuousWithinAt)
    ?_ j e
  exact fun x h g => ⟨_,c.rising (l h) g,c.derivative (l h)⟩

theorem simple (i : t ∈ Icc (0:ℝ) T) (e : w.x.k (w.time t)=0) :
    w.x.v (w.time t)≠0 := by
  intro h
  have y : w.motion.K t=0 := by change w.x.k _/_=0; rw [e,zero_div]
  have z : w.motion.J t=0 := by change w.x.v _/_=0; rw [h,zero_div]
  have p := sq_pos_of_pos (c.pos i)
  simp only [w.motion.w_sq,y,z] at p
  norm_num at p

end Clear

end

/-! ## A bijection with the internal half-cycle indices -/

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

namespace Trip
variable (h : Trip L A q K a b n)

theorem end_phase : h.arc.phase h.t=level ((n:ℤ)+1) := h.phase_eq.trans (level_goal n)

theorem range_level {m : ℤ} (j : t ∈ Ioo (0:ℝ) h.t) (e : h.arc.phase t=level m) :
    1 ≤ m ∧ m ≤ (n:ℤ) := by
  have f := h.signs.clear
  have l := f.after le_rfl (j.2.le.trans h.window.2) j.1 f.start.1.le
  rw [e,level_strict.lt_iff_lt] at l
  have r := f.after j.1.le h.window.2 j.2 e.ge
  rw [h.end_phase,level_strict.lt_iff_lt] at r
  omega

theorem same_level {m : ℤ} (j : s ∈ Ioo (0:ℝ) h.t) (l : t ∈ Ioo (0:ℝ) h.t)
    (e : h.arc.phase s=level m) (k : h.arc.phase t=level m) : s=t := by
  have f := h.signs.clear
  rcases lt_trichotomy s t with a|a|a
  · exact False.elim (k.not_gt (f.after j.1.le (l.2.le.trans h.window.2) a e.ge))
  · exact a
  · exact False.elim (e.not_gt (f.after l.1.le (j.2.le.trans h.window.2) a k.ge))

theorem hits {m : ℤ} (i : 1≤m) (j : m≤(n:ℤ)) :
    ∃ t ∈ Ioo (0:ℝ) h.t, h.arc.phase t=level m := by
  have f := h.signs.clear
  have p : h.arc.phase 0 < level m := f.start.2.trans_le (level_strict.monotone i)
  have y : level m < h.arc.phase h.t := by
    rw [h.end_phase]
    exact level_strict (by omega)
  have c : ContinuousOn h.arc.phase (Icc (0:ℝ) h.t) :=
    fun t i => (f.derivative ⟨i.1,i.2.trans h.window.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t,k,e⟩ := intermediate_value_Icc h.positive.le c
    (show level m ∈ Icc _ _ from ⟨p.le,y.le⟩)
  refine ⟨t,⟨k.1.lt_of_ne ?_,k.2.lt_of_ne ?_⟩,e⟩
  · rintro rfl
    exact p.ne e
  · rintro rfl
    exact y.ne' e

def returnZeros := Ioo (0:ℝ) h.t ∩ {t | h.arc.x.k (h.arc.time t)=0}

theorem hits_iff (j : t ∈ Ioo (0:ℝ) h.t) :
    t ∈ h.returnZeros ↔ ∃ m : ℤ, h.arc.phase t=level m :=
  ⟨fun k => (h.signs.clear.zero_iff ⟨j.1.le,j.2.le.trans h.window.2⟩).mp k.2,
   fun k => ⟨j,(h.signs.clear.zero_iff ⟨j.1.le,j.2.le.trans h.window.2⟩).mpr k⟩⟩

theorem slow_count : h.returnZeros.Finite ∧ h.returnZeros.ncard = n := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice
    (show ∀ i : Fin n, ∃ t, t ∈ Ioo (0:ℝ) h.t ∧ h.arc.phase t=level ((i.val:ℤ)+1) from
      fun i => h.hits (by omega) (by omega))
  have bij : BijOn f univ h.returnZeros := by
    refine ⟨fun i _ => (h.hits_iff (hf i).1).mpr ⟨_,(hf i).2⟩,?_,?_⟩
    · intro i _ j _ e
      have m := level_strict.injective
        (((hf i).2.symm.trans (congrArg h.arc.phase e)).trans (hf j).2)
      exact Fin.ext (by omega)
    · intro t k
      obtain ⟨m,e⟩ := (h.hits_iff k.1).mp k
      have l := h.range_level k.1 e
      let i : Fin n := ⟨(m-1).toNat,by omega⟩
      have q : (i.val:ℤ)+1=m := by unfold i; simp; omega
      exact ⟨i,mem_univ _,h.same_level (hf i).1 k.1 ((hf i).2.trans (congrArg level q)) e⟩
  exact ⟨bij.finite_iff_finite.mp finite_univ,by rw [←bij.ncard_eq]; simp⟩

end Trip

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.pass_level
#print axioms ClosedSimilarity.Limits.Spiral.Clear.start
#print axioms ClosedSimilarity.Limits.Spiral.Clear.rising
#print axioms ClosedSimilarity.Limits.Spiral.Clear.after
#print axioms ClosedSimilarity.Limits.Spiral.Clear.simple
#print axioms ClosedSimilarity.Limits.Spiral.Trip.hits
#print axioms ClosedSimilarity.Limits.Spiral.Trip.slow_count
