import SolitonClassification.Spiral.ReturnLevels
import SolitonClassification.Limits.SignChanges

/-! # From return zeros to distinct and simple inflections over one complete period -/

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

theorem Arc.time_mono (w : Arc L A q K) : StrictMono w.time :=
  fun _ _ h => mul_lt_mul_of_pos_left (add_lt_add_right h _) (pow_pos w.pos _)

theorem Arc.zero_time (w : Arc L A q K) : w.time 0 = w.R^3 := by simp [time]

/-- The departure has positive curvature, with a simple initial zero. -/
structure Outgoing (w : Arc L A q K) : Prop where
  start : 0 < w.x.v 0
  positive : ∀ s ∈ Ioc (0:ℝ) (w.R^3), 0 < w.x.k s

namespace Trip
variable (h : Trip L A q K a b n)

def middle := Ioo (h.arc.R^3) h.duration ∩ {s | h.arc.x.k s=0}

theorem time_bij : BijOn h.arc.time h.returnZeros h.middle := by
  have m := h.arc.time_mono
  refine ⟨fun r i => ⟨⟨h.arc.zero_time.symm.trans_lt (m i.1.1),m i.1.2⟩,i.2⟩,
    m.injective.injOn,?_⟩
  intro s i
  let r := s/h.arc.R^3-1
  have j : h.arc.time r=s := by
    rw [Arc.time,show r=s/h.arc.R^3-1 from rfl,add_sub_cancel,
      mul_div_cancel₀ _ (pow_ne_zero _ h.arc.pos.ne')]
  have l : h.arc.time 0 < h.arc.time r := h.arc.zero_time.trans_lt (i.1.1.trans_eq j.symm)
  exact ⟨r,⟨⟨m.lt_iff_lt.mp l,m.lt_iff_lt.mp (j.trans_lt i.1.2)⟩,
    by change h.arc.x.k (h.arc.time r)=0; rw [j]; exact i.2⟩,j⟩

theorem return_count : h.middle.Finite ∧ h.middle.ncard=n :=
  ⟨h.time_bij.finite_iff_finite.mp h.slow_count.1,h.time_bij.ncard_eq.symm.trans h.slow_count.2⟩

theorem return_time (i : s ∈ Icc (h.arc.R^3) h.duration) :
    ∃ r ∈ Icc (0:ℝ) rightTime, h.arc.time r=s := by
  have m := h.arc.time_mono
  let r := s/h.arc.R^3-1
  have j : h.arc.time r=s := by
    rw [Arc.time,show r=s/h.arc.R^3-1 from rfl,add_sub_cancel,
      mul_div_cancel₀ _ (pow_ne_zero _ h.arc.pos.ne')]
  have l : h.arc.time 0 ≤ h.arc.time r := h.arc.zero_time.le.trans (i.1.trans j.ge)
  exact ⟨r,⟨m.le_iff_le.mp l,(m.le_iff_le.mp (j.le.trans i.2)).trans h.window.2⟩,j⟩

theorem return_simple (i : s ∈ Icc (h.arc.R^3) h.duration) (e : h.arc.x.k s=0) :
    h.arc.x.v s≠0 := by
  obtain ⟨_,j,rfl⟩ := h.return_time i
  exact h.signs.clear.simple j e

end Trip

end

/-! ## Counting both halves without duplicating the central endpoints -/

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

def roots (w : Profile) := Ico (0:ℝ) w.c.period ∩ {s | w.c.k s=0}

def Simple (w : Profile) := ∀ s, w.c.k s=0 → w.c.v s≠0

namespace Trip
variable (h : Trip L A q K a b n)

theorem reflect_k (s : ℝ) : h.arc.x.k (2*h.duration-s) = -h.arc.x.k s :=
  (h.half.finish.symmetry s).1
theorem reflect_v (s : ℝ) : h.arc.x.v (2*h.duration-s) = h.arc.x.v s :=
  (h.half.finish.symmetry s).2.1

theorem inside_middle (i : s ∈ Ioo (0:ℝ) h.duration)
    (f : Outgoing h.arc) (e : h.arc.x.k s=0) : s ∈ h.middle :=
  ⟨⟨lt_of_not_ge (fun k => (f.positive _ ⟨i.1,k⟩).ne' e),i.2⟩,e⟩

theorem middle_inside (i : s ∈ h.middle) : s ∈ Ioo (0:ℝ) h.duration :=
  ⟨(pow_pos h.arc.pos _).trans i.1.1,i.1.2⟩

theorem halve (f : Outgoing h.arc) :
    roots h.profile = insert 0 h.middle ∪
      insert h.duration ((fun t => 2*h.duration-t) '' h.middle) := by
  ext s
  have p := h.duration_pos
  change s ∈ Ico (0:ℝ) (2*h.duration) ∩ {s | h.arc.x.k s=0} ↔ _
  constructor
  · rintro ⟨⟨u,v⟩,e⟩
    change h.arc.x.k s=0 at e
    rcases u.eq_or_lt with rfl|i
    · exact Or.inl (mem_insert _ _)
    rcases lt_trichotomy s h.duration with m|m|m
    · exact Or.inl (mem_insert_of_mem _ (h.inside_middle ⟨i,m⟩ f e))
    · exact Or.inr (mem_insert_iff.mpr (Or.inl m))
    · refine Or.inr (mem_insert_of_mem _ ⟨2*h.duration-s,?_,by ring⟩)
      exact h.inside_middle ⟨by linarith only [v],by linarith only [m]⟩ f
        (by rw [h.reflect_k,e,neg_zero])
  · rintro (i|i)
    · rcases mem_insert_iff.mp i with rfl|i
      · exact ⟨⟨le_rfl,by positivity⟩,h.half.start.inflection⟩
      · have m := h.middle_inside i
        exact ⟨⟨m.1.le,by linarith only [m.2,p]⟩,i.2⟩
    · rcases mem_insert_iff.mp i with rfl|⟨u,l,rfl⟩
      · exact ⟨⟨p.le,by linarith only [p]⟩,h.half.finish.inflection⟩
      · have m := h.middle_inside l
        refine ⟨⟨by linarith only [m.2,p],by linarith only [m.1]⟩,?_⟩
        change h.arc.x.k (2*h.duration-u)=0
        rw [h.reflect_k,show h.arc.x.k u=0 from l.2,neg_zero]

theorem period_count (f : Outgoing h.arc) :
    (roots h.profile).Finite ∧ (roots h.profile).ncard = 2*(n+1) := by
  have p := h.duration_pos
  let g := fun t => 2*h.duration-t
  have l : 0 ∉ h.middle := fun i => lt_irrefl _ (h.middle_inside i).1
  have a (t) (i : t ∈ g '' h.middle) : h.duration<t := by
    obtain ⟨u,m,rfl⟩ := i
    unfold g
    linarith only [(h.middle_inside m).2]
  have r : h.duration ∉ g '' h.middle := fun i => lt_irrefl _ (a _ i)
  have j : Disjoint (insert 0 h.middle) (insert h.duration (g '' h.middle)) := by
    rw [Set.disjoint_left]
    intro t u v
    have k : t<h.duration := (mem_insert_iff.mp u).elim (fun e => e.trans_lt p)
      (fun i => (h.middle_inside i).2)
    exact (mem_insert_iff.mp v).elim k.ne (fun i => (a _ i).not_ge k.le)
  obtain ⟨b,c⟩ := h.return_count
  have y := b.image g
  have i : InjOn g h.middle := fun s _ t _ e => sub_right_injective e
  rw [h.halve f]
  refine ⟨(b.insert _).union (y.insert _),?_⟩
  rw [ncard_union_eq j (b.insert _) (y.insert _),ncard_insert_of_notMem l b,
    ncard_insert_of_notMem r y,i.ncard_image,c,two_mul]

end Trip

end

/-! ## Simplicity at all arclengths and equality with the sign-change count -/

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

theorem first_half (f : Outgoing h.arc) (i : s ∈ Icc (0:ℝ) h.duration)
    (e : h.arc.x.k s=0) : h.arc.x.v s≠0 := by
  rcases i.1.eq_or_lt with rfl|j
  · exact f.start.ne'
  have r : h.arc.R^3 < s := lt_of_not_ge (fun u => (f.positive _ ⟨j,u⟩).ne' e)
  exact h.return_simple ⟨r.le,i.2⟩ e

theorem simple (f : Outgoing h.arc) : Simple h.profile := by
  intro s i
  let c := h.profile.c
  have j : Function.Periodic (fun t => (c.k t,c.v t)) c.period :=
    fun t => Prod.ext (c.periodic_k t) (c.periodic_v t)
  obtain ⟨t,p,m⟩ := j.exists_mem_Ico c.period_pos s 0
  have k : h.arc.x.k t=0 := (congrArg Prod.fst m).symm.trans i
  have l : h.profile.c.v s=h.arc.x.v t := congrArg Prod.snd m
  rw [l]
  rcases le_total t h.duration with r|r
  · exact h.first_half f ⟨p.1,r⟩ k
  have a : t < 0+2*h.duration := p.2
  rw [←h.reflect_v]
  exact h.first_half f ⟨by linarith only [a],by linarith only [r]⟩
    (by rw [h.reflect_k,k,neg_zero])

end Trip

theorem Simple.crossings_eq {w : Profile} (h : Simple w) :
    crossings w.c.k = {s | w.c.k s=0} :=
  Set.ext fun s => ⟨fun i => i.1,fun i => simple_crossing (w.c.dk _) i (h s i)⟩

/-- This count is for the entire period, including the two central
inflections. All zeros are simple, so every zero changes sign. -/
structure Count (w : Profile) (N : ℕ) : Prop where
  simple : Simple w
  finite : (roots w).Finite
  exact_count : (roots w).ncard=N

theorem Count.crossings_count {w : Profile} {N : ℕ} (h : Count w N) :
    (Ico (0:ℝ) w.c.period ∩ crossings w.c.k).ncard=N := by
  rw [h.simple.crossings_eq]
  exact h.exact_count

theorem Trip.count (h : Trip L A q K a b n) (f : Outgoing h.arc) :
    Count h.profile (2*(n+1)) :=
  ⟨h.simple f,(h.period_count f).1,(h.period_count f).2⟩

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Trip.return_count
#print axioms ClosedSimilarity.Limits.Spiral.Trip.return_simple
#print axioms ClosedSimilarity.Limits.Spiral.Trip.halve
#print axioms ClosedSimilarity.Limits.Spiral.Trip.period_count
#print axioms ClosedSimilarity.Limits.Spiral.Trip.simple
#print axioms ClosedSimilarity.Limits.Spiral.Count.crossings_count
#print axioms ClosedSimilarity.Limits.Spiral.Trip.count
