import SolitonClassification.NearMinimum.RotatingLabels

/-! # Intrinsic first-cut labels and simultaneous odd and even representatives -/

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
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

/-- Measure both outward distances from the unique central mark.
The open interval between these sections is traversed in the positive
arclength direction and does not include either section. -/
def waveZeros (p : Profile) (x s t : ℝ) :=
  Ioo (x+s-p.c.period) (x-t) ∩ {r | p.c.k r=0}

structure ReadingAt (p : Profile) (q σ τ : ℝ) (n : ℕ) (x s t : ℝ) : Prop where
  mark : NearMinimum.Mark p x
  only : ∀ z, NearMinimum.Mark p z → z=x
  first : Cut p x 1 q s
  last : Cut p x (-1) q t
  plus : coord (scaled p x 1 s)=σ*q
  minus : coord (scaled p x (-1) t)=τ*q
  count : (waveZeros p x s t).ncard=n

def Code (p : Profile) (q σ τ : ℝ) (n : ℕ) := ∃ x s t, ReadingAt p q σ τ n x s t

theorem Code.unique {σ' τ' : ℝ} {m : ℕ} (a : 0<q)
    (h : Code p q σ τ n) (g : Code p q σ' τ' m) : σ=σ' ∧ τ=τ' ∧ n=m := by
  obtain ⟨x,s,t,l⟩ := h
  obtain ⟨y,u,j,v⟩ := g
  obtain rfl := l.only y v.mark
  obtain rfl := l.first.unique v.first
  obtain rfl := l.last.unique v.last
  exact ⟨mul_right_cancel₀ a.ne' (l.plus.symm.trans v.plus),
    mul_right_cancel₀ a.ne' (l.minus.symm.trans v.minus),l.count.symm.trans v.count⟩

theorem Sheet.code (d : Sheet P y u j σ τ q N) :
    ∀ᶠ n in atTop, Code (P n) q σ τ (N n) := by
  obtain ⟨_,_,_,_,_,_,k⟩ := d.cut
  filter_upwards [only_mark k.left.center.small,k.left.cut,k.right.cut,k.left.signed,
    k.right.signed,d.count] with n o i l h g a
  have y₀ := k.left.center.mark n
  refine ⟨_,_,_,y₀,fun _ b => o.unique b y₀,i,l,h,g,?_⟩
  rw [labels,number,interval_eq (P n) (y n)] at a
  exact a

end Radial

end

/-! ## The odd label is exactly one less than the full count -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

namespace Rotations
variable (g : Rotations q)

theorem identify (i : e^2=1) (k : Tendsto φ atTop atTop)
    (d : Sheet ((units g.profiles i) ∘ φ) y u j σ τ q N) :
    σ=e ∧ τ=e ∧ ∀ᶠ n in atTop, N n=2*(φ n+g.offset)+1 := by
  have a := g.sharp i
  obtain ⟨b,f⟩ := d.spinning i (Eventually.of_forall fun n => (a.counts (φ n)).1)
  refine ⟨b,f,?_⟩
  have x := d.total_count (m:=fun n => 2*(φ n+g.offset+1)) (k.eventually (g.exits i))
    (Eventually.of_forall fun n => (a.counts (φ n)).2.1)
  filter_upwards [x] with n h
  omega

theorem code (a : 0<q) (b : q<ρ) (i : e^2=1) :
    ∀ᶠ n in atTop, Code (units g.profiles i n) q e e (2*(n+g.offset)+1) := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,k,l⟩ := frequently_iff_seq_forall.mp h
  have x := g.sharp i
  obtain ⟨ψ,m,y,σ,τ,r⟩ := select_sheets (x.absolute.sub k)
    (Eventually.of_forall fun n => (x.counts (φ n)).1.unit)
  obtain ⟨u,j,N,d⟩ := r q a b
  obtain ⟨rfl,rfl,f⟩ := g.identify i (k.comp m.tendsto_atTop) d
  obtain ⟨n,t,w⟩ := (f.and d.code).exists
  rw [t] at w
  exact l (ψ n) w

end Rotations
end Radial

end

/-! ## All sufficiently large even codes at the same section height -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

structure Reflections (q : ℝ) where
  c : ℝ
  offset : ℕ
  family : Pure.BranchFamily 1000 (8*q) c
  label : ∀ n, (family.p n).n=n+offset

theorem reflections (a : 0<q) (h : 8*q≤1/10^13) : Nonempty (Reflections q) := by
  obtain ⟨c,_,i⟩ := Pure.branches (by positivity) h
  obtain ⟨N,l⟩ := eventually_atTop.1 i
  choose z e using fun n => l (n+N) (Nat.le_add_left _ _)
  refine ⟨⟨c,N,⟨z,?_⟩,e⟩⟩
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  rw [e]
  exact Nat.le_add_right _ _

namespace Reflections
variable (g : Reflections q)

def profiles (n : ℕ) := (g.family.p n).profile

theorem unit (n : ℕ) : (g.profiles n).a^2+(g.profiles n).b^2=1 := by
  change (1:ℝ)^2+0^2=1
  norm_num

theorem code (a : 0<q) (b : q<ρ) :
    ∀ᶠ n in atTop, Code (g.profiles n) q 1 (-1) (2*(n+g.offset)) := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,k,l⟩ := frequently_iff_seq_forall.mp h
  obtain ⟨ψ,_,y,σ,τ,r⟩ := select_sheets (g.family.vanishing.sub k)
    (Eventually.of_forall fun n => g.unit (φ n))
  obtain ⟨u,j,N,d⟩ := r q a b
  have d' : Sheet (fun n => (g.family.p (φ (ψ n))).profile) y u j σ τ (8*q/8) N := by
    rw [show 8*q/8=q by ring]
    exact d
  obtain ⟨rfl,rfl,f⟩ := Pure.identify d'
  obtain ⟨n,t,w⟩ := (f.and d.code).exists
  rw [t,g.label] at w
  exact l (ψ n) w

end Reflections
end Radial

end

/-! ## Simultaneous construction of both canonical families at one fixed section -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

/-- Both sequences are indexed by a half-count up to the fixed
offsets. The actual integer labels are read from their first cuts. -/
structure Families where
  height : ℝ
  pos : 0<height
  small : height<ρ
  odd : Rotations height
  even : Reflections height

theorem families : Nonempty Families := by
  obtain ⟨q,a,b,h,⟨r⟩⟩ := rotations
  obtain ⟨f⟩ := reflections a h
  exact ⟨⟨q,a,b,r,f⟩⟩

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Code.unique
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.code
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotations.identify
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotations.code
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.reflections
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Reflections.code
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.families
