import SolitonClassification.NearMinimum.SignedPhases
import SolitonClassification.Spiral.ReturnLevels

/-! # Exact phase, parity and simple inflections of the physical wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

namespace Regular
variable (h : Regular Z a b σ τ)
include h

theorem simple (i : x∈Icc a b) (k : Z.K x=0) : Z.J x≠0 := by
  intro j
  have m := sq_pos_of_pos (h.pos x i)
  rw [Z.w_sq,k,j] at m
  norm_num at m

theorem hit (i : x∈Icc a b) :
    Z.K x=0 ↔ ∃ m : ℤ, fwd Z a σ x=level m := by
  have e : σ≠0 := by intro c;have q := h.first;rw [c] at q;norm_num at q
  change Z.K x=0 ↔ ∃ m : ℤ, fwd Z a σ x=(m:ℝ)*(cycle/2)
  rw [←M_zero_iff,(h.inc i).1,Motion.m,mul_eq_zero,div_eq_zero_iff]
  simp only [e,(Z.r_pos (h.pos x i)).ne',false_or,or_false]

theorem rising {m : ℤ} (i : x∈Icc a b) (p : fwd Z a σ x=level m) : 0<Z.clock x := by
  have k := (h.hit i).mpr ⟨m,p⟩
  rw [Motion.clock,Motion.m,k,zero_div,zero_mul,zero_div,sub_zero]
  exact _root_.half_pos (mul_pos Z.hp (Z.r_pos (h.pos x i)))

theorem after {m : ℤ} (l : a≤s) (r : t≤b) (g : s<t) (y : level m≤fwd Z a σ s) :
    level m<fwd Z a σ t := by
  have k := Icc_subset_Icc l r
  apply pass_level (fun x i => (h.derivative (k i)).continuousAt.continuousWithinAt) _ g y
  exact fun x i j => ⟨_,h.rising (k i) j,h.derivative (k i)⟩

theorem positive : 0<total Z a b σ τ := by
  have i : level 0=0 := by simp [level]
  have j := h.after le_rfl le_rfl h.ordered (m:=0) (by rw [i];exact h.corners.1.1.le)
  rw [i] at j
  exact add_pos j h.corners.2.1

end Regular
end Wave

end

/-! ## Odd and even oscillation labels from the signs at the two cuts -/

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

structure Label (Z : Motion) (a b σ τ : ℝ) (n : ℕ) : Prop extends Regular Z a b σ τ where
  exact_phase : total Z a b σ τ=level ((n:ℤ)+1)
  parity : Even n ↔ σ= -τ

theorem Regular.label (h : Regular Z a b σ τ) : ∃ n, Label Z a b σ τ n := by
  have k := h.terminal
  have i : (σ*τ)^2=1 := by rw [mul_pow,h.first,h.last,one_mul]
  have j : σ*τ= -1 ↔ σ= -τ := by
    constructor
    · intro e
      calc
        σ = σ*τ*τ := by rw [mul_assoc,←sq,h.last,mul_one]
        _ = -τ := by rw [e,neg_one_mul]
    rintro rfl
    rw [neg_mul,←sq,h.last]
  rcases cases_sign i with g|g
  · obtain ⟨n,m,t⟩ := V_return (k.trans g) h.positive
    refine ⟨2*n-1,h,?_,?_⟩
    · rw [t,level,Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [←j,g,Nat.even_iff]
    constructor
    · intro e;omega
    norm_num
  have c := (Selected.half_motion (total Z a b σ τ)).2
  rw [k,g,neg_neg] at c
  obtain ⟨n,m,t⟩ := V_return c (add_pos h.positive (_root_.half_pos cycle_pos))
  refine ⟨2*n-2,h,?_,?_⟩
  · rw [level,Nat.cast_sub (by omega)]
    push_cast
    linarith only [t]
  rw [←j,g,Nat.even_iff]
  exact iff_of_true (by omega) rfl

variable {n : ℕ}

theorem Label.sum (h : Label Z a b σ τ n) (i : x∈Icc a b) :
    fwd Z a σ x+rev Z b τ x=level ((n:ℤ)+1) := (h.toRegular.sum i).trans h.exact_phase

def phase (Z : Motion) (s e σ x : ℝ) := angle Z s e σ x-crest
def target (n : ℕ) := (n:ℝ)*(cycle/2)

theorem Label.phase_sum (h : Label Z a b σ τ n) (i : x∈Icc a b) :
    phase Z a 1 σ x+phase Z b (-1) τ x=target n := by
  have j := h.sum i
  unfold fwd rev level at j
  push_cast at j
  unfold phase target
  rw [quarter]
  linarith only [j]

end Wave

end

/-! ## The exact range and uniqueness of the integer zero levels -/

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

variable {n : ℕ}

namespace Label
variable (h : Label Z a b σ τ n)
include h

theorem ends :
    level 0<fwd Z a σ a ∧ fwd Z a σ a<level 1 ∧
    level n<fwd Z a σ b ∧ fwd Z a σ b<level ((n:ℤ)+1) := by
  obtain ⟨⟨l,u⟩,r,v⟩ := h.corners
  have i := h.sum (right_mem_Icc.mpr h.ordered.le)
  simp only [level,Int.cast_zero,Int.cast_one,zero_mul,one_mul,Int.cast_add] at i ⊢
  exact ⟨l,u.trans half_bounds.2,by linarith only [i,v,half_bounds.2],
    by linarith only [i,r]⟩

theorem range_level {m : ℤ} (i : x∈Ioo a b) (k : fwd Z a σ x=level m) :
    1≤m ∧ m≤(n:ℤ) := by
  obtain ⟨l,_,_,r⟩ := h.ends
  constructor
  · have g := h.after le_rfl i.2.le i.1 l.le
    rw [k,level_strict.lt_iff_lt] at g
    omega
  have g := (h.after i.1.le le_rfl i.2 k.ge).trans r
  rw [level_strict.lt_iff_lt] at g
  omega

theorem same {m : ℤ} (i : s∈Ioo a b) (j : t∈Ioo a b) (r : fwd Z a σ s=level m)
    (v : fwd Z a σ t=level m) : s=t := by
  rcases lt_trichotomy s t with p|p|p
  · exact False.elim (v.not_gt (h.after i.1.le j.2.le p r.ge))
  · exact p
  exact False.elim (r.not_gt (h.after j.1.le i.2.le p v.ge))

theorem hits {m : ℤ} (i : 1≤m) (j : m≤(n:ℤ)) : ∃ t∈Ioo a b, fwd Z a σ t=level m := by
  have p := h.ends.2.1.trans_le (level_strict.monotone i)
  have y := (level_strict.monotone j).trans_lt h.ends.2.2.1
  have c : ContinuousOn (fwd Z a σ) (Icc a b) :=
    fun _ k => (h.derivative k).continuousAt.continuousWithinAt
  obtain ⟨t,k,e⟩ := intermediate_value_Icc h.ordered.le c
    (show level m ∈ Icc _ _ from ⟨p.le,y.le⟩)
  refine ⟨t,⟨k.1.lt_of_ne ?_,k.2.lt_of_ne ?_⟩,e⟩
  · rintro rfl
    exact p.ne e
  · rintro rfl
    exact y.ne' e

end Label
end Wave

end

/-! ## Count actual curvature zeros on the open interval between cuts -/

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

variable {n : ℕ}
def zeros (Z : Motion) (a b : ℝ) := Ioo a b ∩ {x | Z.K x=0}

theorem Label.count (h : Label Z a b σ τ n) :
    (zeros Z a b).Finite ∧ (zeros Z a b).ncard=n := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice
    (show ∀ i : Fin n, ∃ t∈Ioo a b, fwd Z a σ t=level ((i.val:ℤ)+1) from
      fun i => h.hits (by omega) (by omega))
  have bij : BijOn f univ (zeros Z a b) := by
    refine ⟨fun i _ => ⟨(hf i).1,(h.hit (Ioo_subset_Icc_self (hf i).1)).mpr
      ⟨_,(hf i).2⟩⟩,?_,?_⟩
    · intro i _ j _ e
      have m := level_strict.injective
        (((hf i).2.symm.trans (congrArg (fwd Z a σ) e)).trans (hf j).2)
      exact Fin.ext (by omega)
    · intro t k
      obtain ⟨m,e⟩ := (h.hit (Ioo_subset_Icc_self k.1)).mp k.2
      have l := h.range_level k.1 e
      let i : Fin n := ⟨(m-1).toNat,by omega⟩
      have q : (i.val:ℤ)+1=m := by unfold i; simp; omega
      exact ⟨i,mem_univ _,h.same (hf i).1 k.1 ((hf i).2.trans (congrArg level q)) e⟩
  exact ⟨bij.finite_iff_finite.mp finite_univ,by rw [←bij.ncard_eq]; simp⟩

theorem Label.unique {m : ℕ} (h : Label Z a b σ τ n) (g : Label Z a b σ τ m) : n=m :=
  h.count.2.symm.trans g.count.2

def physical (p : Profile) (a b : ℝ) :=
  Ioo (p.arcAt a) (p.arcAt b) ∩ {s | p.c.k s=0}

variable {p : Profile}

theorem transport (p : Profile) (a b : ℝ) :
    BijOn p.arcAt (zeros p.slow a b) (physical p a b) := by
  have m : StrictMono p.arcAt := fun _ _ g => add_lt_add_right
    (mul_lt_mul_of_pos_left g p.Ap) _
  have k (s : ℝ) : p.slow.K s=0 ↔ p.c.k (p.arcAt s)=0 := by
    change p.c.k _/p.A=0 ↔ _
    rw [div_eq_zero_iff,or_iff_left p.Ap.ne']
  refine ⟨fun s h => ⟨⟨m h.1.1,m h.1.2⟩,(k s).mp h.2⟩,m.injective.injOn,?_⟩
  intro x h
  have g := inverse p x
  refine ⟨_,⟨?_,(k _).mpr (by rw [g];exact h.2)⟩,g⟩
  rw [mem_Ioo,←m.lt_iff_lt,←m.lt_iff_lt (a:=atSlow p x),g]
  exact h.1

theorem Label.physical_count (h : Label p.slow a b σ τ n) :
    (physical p a b).Finite ∧ (physical p a b).ncard=n := by
  have i := transport p a b
  exact ⟨i.finite_iff_finite.mp h.count.1,i.ncard_eq.symm.trans h.count.2⟩

theorem Label.physical_simple (h : Label p.slow a b σ τ n) (i : s∈physical p a b) :
    p.c.v s≠0 := by
  obtain ⟨t,j,rfl⟩ := (transport p a b).surjOn i
  have l := h.simple (Ioo_subset_Icc_self j.1) j.2
  change p.c.v (p.arcAt t)/p.A^2≠0 at l
  exact fun k => l (by rw [k,zero_div])

end Wave

end

/-! ## The two selected sections delimit an exactly labeled wave -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {j : ℕ → ℝ}

def number (p : Profile) (u j : ℝ) :=
  (Wave.physical p (parameter 1 u) (parameter (-1) j)).ncard

structure CutPair (P : ℕ → Profile) (Y W : ℝ → ℂ) (y f r : ℕ → ℝ) (v w : Vector4)
    (σ τ q : ℝ) (u j : ℕ → ℝ) : Prop where
  left : Selected P Y W y (e:=1) (by norm_num) f v σ q u
  right : Selected P Y W y (e:= -1) (by norm_num) r w τ q j

theorem Pair.sections (b : Pair P Y W y f r v w σ τ) (a : 0<q) (h : q<ρ) :
    ∃ u j, CutPair P Y W y f r v w σ τ q u j := by
  obtain ⟨u,l⟩ := b.left.select a h
  obtain ⟨j,m⟩ := b.right.select a h
  exact ⟨u,j,l,m⟩

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem sub (h : Tendsto φ atTop atTop) :
    CutPair (P ∘ φ) Y W (y ∘ φ) (f ∘ φ) (r ∘ φ) v w σ τ q (u ∘ φ) (j ∘ φ) :=
  ⟨c.left.sub h,c.right.sub h⟩

theorem label : ∀ᶠ n in atTop, Wave.Label (P n).slow (parameter 1 (u n))
    (parameter (-1) (j n)) σ τ (number (P n) (u n) (j n)) := by
  filter_upwards [wave c.left c.right] with n g
  obtain ⟨m,i⟩ := g.label
  rw [number,i.physical_count.2]
  exact i

theorem parity : ∀ᶠ n in atTop, Even (number (P n) (u n) (j n)) ↔ σ= -τ :=
  c.label.mono fun _ k => k.parity

end CutPair

theorem interval_eq (p : Profile) (x u j : ℝ) :
    Wave.physical p (parameter 1 u) (parameter (-1) j)=
      Ioo (x+run p x 1 u-p.c.period) (x-run p x (-1) j) ∩ {s | p.c.k s=0} := by
  change Ioo (clock _ _ _) (clock _ _ _) ∩ _=_
  rw [run,run,right,left]
  ring_nf

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.simple
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.hit
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.rising
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.positive
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.label
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Label.phase_sum
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Label.hits
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Label.range_level
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Label.physical_count
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Label.physical_simple
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Pair.sections
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.label
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.parity
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.interval_eq
