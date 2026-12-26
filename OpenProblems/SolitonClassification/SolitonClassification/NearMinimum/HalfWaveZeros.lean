import SolitonClassification.NearMinimum.HalfCycleSharp

/-! # Counting the two halves of the reflected wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Spiral
open BernoulliGeometry (arc arc_zero arc_strictMono)

theorem positive_K : 0<p.z.motion.K 0 := by
  have h := p.z.passage.mark
  have a := (h.inlet h.tip).a.1
  have r := p.z.pos
  have w := h.positive
  have b : 0<p.z.x.k (p.z.R^3)/p.z.R := lt_of_lt_of_le (by positivity) a
  have k : 0<p.z.x.k (p.z.R^3) := by simpa using (lt_div_iff₀ r).mp b
  change 0<p.z.x.k (p.z.time 0)/p.z.R^3
  rw [Run.time,add_zero,mul_one]
  exact div_pos k (by positivity)

theorem zero_iff (i : t∈Icc 0 rightTime) :
    p.z.x.k (p.z.time t)=0 ↔ ∃ n : ℤ, p.z.phase t=n*(cycle/2) := by
  rw [←M_zero_iff,(p.z.exact_oval Ray.right_pos p.clear t i).1,Motion.m,div_eq_zero_iff,
    or_iff_left (p.z.motion.r_pos (p.z.floor_pos.trans (p.clear t i))).ne']
  change _ ↔ p.z.x.k (p.z.time t)/p.z.R^3=0
  rw [div_eq_zero_iff,or_iff_left (pow_ne_zero _ p.z.pos.ne')]

theorem start : level 0 < p.z.phase 0 ∧ p.z.phase 0 < level 1 := by
  have h : p.z.phase 0 = Ray.ovalStart (p.z.motion.K 0/Ray.rootAt p.z.floor (p.z.motion.w 0)) := by
    rw [Run.phase,Ray.liftPhase,intervalIntegral.integral_same,add_zero]
  have j : 0 < Ray.rootAt p.z.floor (p.z.motion.w 0) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (lt_of_lt_of_le p.z.floor_pos (le_max_left _ _)))
  have e := div_pos p.positive_K j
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

theorem rising {m : ℤ} (i : t ∈ Icc (0:ℝ) rightTime) (e : p.z.phase t = level m) :
    0 < p.z.motion.clock t := by
  have a : p.z.motion.m t=0 := (p.z.exact_oval Ray.right_pos p.clear t i).1.symm.trans ((M_zero_iff _).mpr ⟨m,e⟩)
  rw [Motion.clock,a,zero_mul,zero_div,sub_zero]
  exact _root_.half_pos (mul_pos p.z.motion.hp (p.z.motion.r_pos (p.z.floor_pos.trans (p.clear t i))))

theorem after {m : ℤ} (u : 0≤s) (v : t≤rightTime) (j : s<t) (e : level m ≤ p.z.phase s) :
    level m < p.z.phase t := by
  have l : Icc s t ⊆ Icc (0:ℝ) rightTime := Icc_subset_Icc u v
  refine pass_level (fun x h => (p.z.phase_d p.clear (l h)).continuousAt.continuousWithinAt)
    ?_ j e
  exact fun x h g => ⟨_,p.rising (l h) g,p.z.phase_d p.clear (l h)⟩

theorem end_levels :
    level (p.n:ℤ)<p.z.phase p.t ∧ p.z.phase p.t<level ((p.n:ℤ)+1) := by
  rw [p.cycle_eq,Wave.quarter,level,level]
  push_cast
  constructor <;> linarith only [cycle_pos]

end Branch
end Pure

end

/-! ## Exactly n zeros on the outward wave half -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Spiral
open BernoulliGeometry (arc arc_zero arc_strictMono)

theorem range_level {m : ℤ} (j : t ∈ Ioo (0:ℝ) p.t) (e : p.z.phase t=level m) :
    1 ≤ m ∧ m ≤ (p.n:ℤ) := by
  have l := p.after le_rfl (j.2.le.trans p.times.2) j.1 p.start.1.le
  rw [e,level_strict.lt_iff_lt] at l
  have r := p.after j.1.le p.times.2 j.2 e.ge
  have b := level_strict.lt_iff_lt.mp (r.trans p.end_levels.2)
  omega

theorem same_level {m : ℤ} (j : s ∈ Ioo (0:ℝ) p.t) (l : t ∈ Ioo (0:ℝ) p.t)
    (e : p.z.phase s=level m) (k : p.z.phase t=level m) : s=t := by
  rcases lt_trichotomy s t with a|a|a
  · exact False.elim (k.not_gt (p.after j.1.le (l.2.le.trans p.times.2) a e.ge))
  · exact a
  · exact False.elim (e.not_gt (p.after l.1.le (j.2.le.trans p.times.2) a k.ge))

theorem hits {m : ℤ} (i : 1≤m) (j : m≤(p.n:ℤ)) :
    ∃ t ∈ Ioo (0:ℝ) p.t, p.z.phase t=level m := by
  have x : p.z.phase 0 < level m := p.start.2.trans_le (level_strict.monotone i)
  have y : level m < p.z.phase p.t := by
    exact (level_strict.monotone j).trans_lt p.end_levels.1
  have c : ContinuousOn p.z.phase (Icc (0:ℝ) p.t) :=
    fun t i => (p.z.phase_d p.clear ⟨i.1,i.2.trans p.times.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t,k,e⟩ := intermediate_value_Icc (Ray.left_pos.trans_le p.times.1).le c
    (show level m ∈ Icc _ _ from ⟨x.le,y.le⟩)
  refine ⟨t,⟨k.1.lt_of_ne ?_,k.2.lt_of_ne ?_⟩,e⟩
  · rintro rfl
    exact x.ne e
  · rintro rfl
    exact y.ne' e

def returnZeros := Ioo (0:ℝ) p.t ∩ {t | p.z.x.k (p.z.time t)=0}

theorem hits_iff (j : t ∈ Ioo (0:ℝ) p.t) :
    t ∈ p.returnZeros ↔ ∃ m : ℤ, p.z.phase t=level m :=
  ⟨fun k => (p.zero_iff ⟨j.1.le,j.2.le.trans p.times.2⟩).mp k.2,
   fun k => ⟨j,(p.zero_iff ⟨j.1.le,j.2.le.trans p.times.2⟩).mpr k⟩⟩

theorem slow_count : p.returnZeros.Finite ∧ p.returnZeros.ncard = p.n := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice
    (show ∀ i : Fin p.n, ∃ t, t ∈ Ioo (0:ℝ) p.t ∧ p.z.phase t=level ((i.val:ℤ)+1) from
      fun i => p.hits (by omega) (by omega))
  have bij : BijOn f univ p.returnZeros := by
    refine ⟨fun i _ => (p.hits_iff (hf i).1).mpr ⟨_,(hf i).2⟩,?_,?_⟩
    · intro i _ j _ e
      have m := level_strict.injective
        (((hf i).2.symm.trans (congrArg p.z.phase e)).trans (hf j).2)
      exact Fin.ext (by omega)
    · intro t k
      obtain ⟨m,e⟩ := (p.hits_iff k.1).mp k
      have l := p.range_level k.1 e
      let i : Fin p.n := ⟨(m-1).toNat,by omega⟩
      have q : (i.val:ℤ)+1=m := by unfold i; simp; omega
      exact ⟨i,mem_univ _,p.same_level (hf i).1 k.1 ((hf i).2.trans (congrArg level q)) e⟩
  exact ⟨bij.finite_iff_finite.mp finite_univ,by rw [←bij.ncard_eq]; simp⟩

theorem time_mono : StrictMono p.z.time :=
  fun _ _ h => mul_lt_mul_of_pos_left (add_lt_add_right h _) (pow_pos p.z.pos _)

theorem zero_time : p.z.time 0=p.z.R^3 := by simp [Run.time]

def middle := Ioo (p.z.R^3) p.half ∩ {s | p.z.x.k s=0}

theorem time_bij : BijOn p.z.time p.returnZeros p.middle := by
  have m := p.time_mono
  refine ⟨fun r i => ⟨⟨p.zero_time.symm.trans_lt (m i.1.1),m i.1.2⟩,i.2⟩,
    m.injective.injOn,?_⟩
  intro s i
  let r := s/p.z.R^3-1
  have j : p.z.time r=s := by
    rw [Run.time,show r=s/p.z.R^3-1 from rfl,add_sub_cancel,
      mul_div_cancel₀ _ (pow_ne_zero _ p.z.pos.ne')]
  have l : p.z.time 0 < p.z.time r := p.zero_time.trans_lt (i.1.1.trans_eq j.symm)
  exact ⟨r,⟨⟨m.lt_iff_lt.mp l,m.lt_iff_lt.mp (j.trans_lt i.1.2)⟩,
    by change p.z.x.k (p.z.time r)=0; rw [j]; exact i.2⟩,j⟩

theorem return_count : p.middle.Finite ∧ p.middle.ncard=p.n :=
  ⟨p.time_bij.finite_iff_finite.mp p.slow_count.1,p.time_bij.ncard_eq.symm.trans p.slow_count.2⟩

end Branch
end Pure

end

/-! ## Count only the zeros between the two departures -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)
open Spiral
open BernoulliGeometry (arc arc_zero arc_strictMono)

theorem reflect_k (s : ℝ) : p.z.x.k (p.length-s)=p.z.x.k s :=
  (p.z.x.mirror p.velocity p.axis s).1

theorem midpoint_ne : p.z.x.k p.half≠0 := by
  intro h
  have i := p.z.floor_pos.trans
    (p.clear p.t ⟨Ray.left_pos.le.trans p.times.1,p.times.2⟩)
  have y : p.z.motion.K p.t=0 := by change p.z.x.k p.half/_=0;rw [h,zero_div]
  have z : p.z.motion.J p.t=0 := by change p.z.x.v p.half/_=0;rw [p.velocity,zero_div]
  have b := sq_pos_of_pos i
  simp only [p.z.motion.w_sq,y,z] at b
  norm_num at b

def window := Ioo (p.z.R^3) (p.length-p.z.R^3) ∩ {s | p.profile.c.k s=0}

theorem split_window : p.window=p.middle ∪ (fun s => p.length-s) '' p.middle := by
  ext s
  have r : p.length=2*p.half := rfl
  change s∈Ioo (p.z.R^3) (p.length-p.z.R^3) ∩ {s | p.z.x.k s=0} ↔ _
  constructor
  · rintro ⟨⟨i,j⟩,e⟩
    change p.z.x.k s=0 at e
    rcases lt_trichotomy s p.half with v|v|v
    · exact Or.inl ⟨⟨i,v⟩,e⟩
    · exact False.elim (p.midpoint_ne (v ▸ e))
    refine Or.inr ⟨p.length-s,⟨⟨by linarith only [j],by linarith only [r,v]⟩,?_⟩,by ring⟩
    exact (p.reflect_k s).trans e
  rintro (⟨⟨i,j⟩,e⟩|⟨u,⟨⟨i,j⟩,e⟩,rfl⟩)
  · exact ⟨⟨i,by linarith only [i,j,r]⟩,e⟩
  exact ⟨⟨by linarith only [r,i,j],by linarith only [i]⟩,(p.reflect_k u).trans e⟩

theorem wave_count : p.window.Finite ∧ p.window.ncard=2*p.n := by
  let g := fun t => p.length-t
  have j : Disjoint p.middle (g '' p.middle) := by
    rw [Set.disjoint_left]
    rintro s h ⟨u,m,rfl⟩
    have l := h.1.2
    unfold g length at l
    linarith only [l,m.1.2]
  obtain ⟨b,d⟩ := p.return_count
  have i : InjOn g p.middle := fun _ _ _ _ e => sub_right_injective e
  rw [p.split_window]
  refine ⟨b.union (b.image g),?_⟩
  rw [ncard_union_eq j b (b.image g),i.ncard_image,d,two_mul]

end Branch
end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.end_levels
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.after
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.slow_count
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.return_count
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.wave_count
