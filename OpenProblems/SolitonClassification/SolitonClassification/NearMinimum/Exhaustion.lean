import SolitonClassification.NearMinimum.IndexedProfiles

/-! # Exhaustion by the indexed models and rigidity in a fixed excess window -/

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
variable {Q : ℕ → Profile} {z : Profile} {l : ℕ} {b' : ℝ}

theorem period_transport {w : ℝ} (h : Congruent p z x t) (f : Function.Periodic z.X w) :
    Function.Periodic p.X w := by
  obtain ⟨E,_,a⟩ := h
  intro s
  have i := (a (s-x+w)).1
  have j := (a (s-x)).1
  rw [show x+(s-x+w)=s+w by ring,←add_assoc t,f] at i
  rw [add_sub_cancel] at j
  exact i.trans j.symm

/-- Two actual periods agree after rigid rotation about the generator
center and translation of the arclength parameter. -/
def SamePeriod (p z : Profile) :=
  p.c.period=z.c.period ∧ ∃ x y, SameSeed p z x y ∧ Congruent p z x y

theorem SameSeed.period (h : SameSeed p z x t) (a : LeastPeriod p) (b : LeastPeriod z) :
    SamePeriod p z := by
  have v : SameSeed z p t x := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  refine ⟨le_antisymm (a _ z.c.period_pos ?_) (b _ p.c.period_pos ?_),x,t,h,h.congruent⟩
  · exact period_transport h.congruent z.c.lowBendingCurve.curve_periodic
  exact period_transport v.congruent p.c.lowBendingCurve.curve_periodic

theorem Sheet.recover {σ' τ' : ℝ} {N' : ℕ → ℕ}
    (d : Sheet P y u j σ τ q N) (a : 0<q)
    (g : ∀ᶠ n in atTop, Code (P n) q σ' τ' (N' n)) :
    Sheet P y u j σ' τ' q N' := by
  have k := (d.code.and g).mono (fun _ h => Code.unique a h.1 h.2)
  obtain ⟨_,rfl,rfl,_⟩ := k.exists
  exact ⟨d.cut,d.small,d.unit,(d.count.and k).mono fun _ h => h.1.trans h.2.2.2⟩

end Radial

end

/-! ## Compare an arbitrary signed sequence to the indexed model -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {Q : ℕ → Profile} {z : Profile} {l : ℕ} {b' : ℝ}

theorem Sheet.match_model (g : Families) (d : Sheet P y u j σ τ g.height N)
    (i : σ^2=1) :
    ∀ᶠ n in atTop, SamePeriod (P n) (g.model i τ (N n)) := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,k,l⟩ := frequently_iff_seq_forall.mp h
  have m := d.many.comp k
  let V := g.model i τ ∘ (N ∘ φ)
  have v : Vanishing V := (g.vanishing i τ).sub m
  obtain ⟨ψ,o,x,a,b,f⟩ := select_sheets v (Eventually.of_forall fun n => g.unit i τ _)
  obtain ⟨r,s,U,w⟩ := f g.height g.pos g.small
  have t := o.tendsto_atTop
  have c := w.recover (σ':=σ) (τ':=τ) (N':=N ∘ φ ∘ ψ) g.pos
    ((((m.comp t).eventually (g.code i d.turn_signs.2.1)).and ((k.comp t).eventually d.fits)).mono
      fun _ h => h.1 h.2)
  have p := (d.sub (k.comp t)).unique c
  obtain ⟨_,_,_,_,_,_,b'⟩ := d.cut
  obtain ⟨n,⟨e,_⟩,j₁,j₂⟩ := (p.and (((k.comp t).eventually b'.left.center.small.primitive).and
    (t.eventually v.primitive))).exists
  exact l (ψ n) (e.period j₁ j₂)

end Radial

end

/-! ## Every sequence of small absolute excess is exhausted by the models -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
namespace Families
variable (g : Families) (i : σ^2=1)

def Classified (l : ℕ) (p : Profile) :=
  ∃ (σ τ : ℝ) (i : σ^2=1) (_ : τ^2=1) (n : ℕ),
    l≤n ∧ Fits σ τ n ∧ Code p g.height σ τ n ∧
    Code (g.model i τ n) g.height σ τ n ∧
    Geometry (g.model i τ n) σ τ n ∧ SamePeriod p (g.model i τ n)

theorem classification (h : Vanishing P) (l : ℕ) :
    ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1 → g.Classified l (P n) := by
  by_contra b
  rw [not_eventually] at b
  push Not at b
  obtain ⟨φ,k,r⟩ := frequently_iff_seq_forall.mp b
  obtain ⟨ψ,t,z,s,m,w⟩ := select_sheets (h.sub k) (Eventually.of_forall fun n => (r n).1)
  obtain ⟨u,j,N,d⟩ := w g.height g.pos g.small
  obtain ⟨a,e,_⟩ := d.turn_signs
  have y := d.match_model g a
  have v := d.many
  obtain ⟨n,f,c,p,x,b',k'⟩ :=
    ((v.eventually (eventually_ge_atTop l)).and (d.fits.and (d.code.and
      ((v.eventually (g.code a e)).and ((v.eventually (g.geometry a e)).and y))))).exists
  exact (r (ψ n)).2 ⟨s,m,a,e,N n,f,c,p,x c,b' c,k'⟩

theorem window (l : ℕ) :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → p.c.period-minLength*p.A≤η →
      p.a^2+p.b^2=1 → g.Classified l p :=
  small_excess (Q:=fun p => p.a^2+p.b^2=1 → g.Classified l p) (fun _ h => g.classification h l)

theorem Classified.identified {g : Families} {l : ℕ}
    (h : g.Classified l p) (c : Code p g.height σ τ n) (i : σ^2=1) :
    SamePeriod p (g.model i τ n) := by
  obtain ⟨r,s,a,_,m,_,_,v,_,_,u⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := v.unique g.pos c
  exact u

end Families
end Radial

end

/-! ## Rigidity of two periods carrying the same signed label -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
variable {Q : ℕ → Profile} {z : Profile} {l : ℕ} {b' : ℝ}

theorem SamePeriod.symm (h : SamePeriod p z) : SamePeriod z p := by
  obtain ⟨a,x,y,f,_⟩ := h
  have v : SameSeed z p y x := ⟨f.1.symm,f.2.1.symm,f.2.2.symm⟩
  exact ⟨a.symm,_,_,v,v.congruent⟩

theorem SamePeriod.trans {w : Profile} (h : SamePeriod p z) (v : SamePeriod z w) :
    SamePeriod p w := by
  obtain ⟨a,x,y,f,_⟩ := h
  obtain ⟨b,t,r,k,_⟩ := v
  have u := k.translated (y-t)
  rw [add_sub_cancel] at u
  have i : SameSeed p w x (r+(y-t)) :=
    ⟨f.1.trans k.1,f.2.1.trans k.2.1,f.2.2.trans u⟩
  exact ⟨a.trans b,x,_,i,i.congruent⟩

theorem Families.rigid (g : Families) {l : ℕ} (a : g.Classified l p) (b : g.Classified l z)
    (c : Code p g.height σ τ n) (d : Code z g.height σ τ n) : SamePeriod p z := by
  have s : σ^2=1 := by
    obtain ⟨_,_,h,_,_,_,_,u,_⟩ := a
    rw [←(u.unique g.pos c).1]
    exact h
  exact (a.identified c s).trans (b.identified d s).symm

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.SameSeed.period
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.recover
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.match_model
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.classification
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.window
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.Classified.identified
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.rigid
