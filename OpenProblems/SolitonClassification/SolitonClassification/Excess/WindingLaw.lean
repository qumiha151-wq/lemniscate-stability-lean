import SolitonClassification.Excess.AngleSectors

/-! # Winding quantization and genuine rotation in the zero-turn case -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

theorem matched {f' : ℕ → ℝ} {v' : Vector4}
    (a : EndData P Y W (e:=1) (by norm_num) f v σ)
    (b : EndData P Y W (e:=-1) (by norm_num) f' v' τ) : Choice P σ τ := by
  obtain ⟨_,k⟩ := a.reading
  obtain ⟨_,l⟩ := b.reading
  have o : Opposed (endArc P 1 (by norm_num)) (endArc P (-1) (by norm_num)) Ray.center := by
    refine ⟨fun _ => rfl,?_⟩
    intro n
    simp only [endArc,kick_at]
    ring
  have h : primitive Ray.center=centreMass := center_primitive
  have g := k.matching l o (by rw [h];exact centreMass_pos)
  rw [h] at g
  exact a.short.choice ⟨a.sign.sq,b.sign.sq,g.1,g.2⟩

end Winding

variable {P : ℕ → Profile} {σ τ : ℝ}

def turns (p : Profile) := p.rotation/(2*π)

structure TurnChoice (P : ℕ → Profile) (σ τ : ℝ) : Prop extends Choice P σ τ where
  count : ∀ᶠ n in atTop, turns (P n)=(σ-τ)/2

theorem Vanishing.signed (g : Vanishing P) :
    ∃ φ, StrictMono φ ∧ ∃ σ τ, TurnChoice (P ∘ φ) σ τ := by
  have h := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp g.high).congr
    (fun n => (P n).A_sq)
  obtain ⟨φ,l,Y,W,m⟩ := Profile.compact (p:=P) h
  have k : Short (P ∘ φ) Y W := ⟨m,g.critical.leading.comp l.tendsto_atTop⟩
  obtain ⟨u,i,f,v,σ,d⟩ := Winding.selectEnd k (e:=1) (by norm_num)
  obtain ⟨r,j,f',v',τ,b⟩ := Winding.selectEnd d.short (e:= -1) (by norm_num)
  have a := d.sub j.tendsto_atTop
  have c := (l.comp i).comp j
  refine ⟨_,c,σ,τ,Winding.matched a b,?_⟩
  filter_upwards [Winding.turn (g.sub c.tendsto_atTop) a b] with n e
  rw [turns,e]
  have y := pi_pos
  field_simp

end

/-! ## The whole sequence satisfies the signed transverse law and the pitch identity -/

section
variable {P : ℕ → Profile} {σ τ β : ℝ}

namespace Vanishing
variable (g : Vanishing P)
include g

theorem three : ∀ᶠ n in atTop, turns (P n) ∈ ({-1,0,1} : Set ℝ) := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,l,k⟩ := frequently_iff_seq_forall.mp h
  obtain ⟨ψ,_,σ,τ,a⟩ := (g.sub l).signed
  obtain ⟨n,m⟩ := a.count.exists
  apply k (ψ n)
  simp only [Function.comp_def] at m
  rw [m]
  rcases cases_sign a.left with rfl|rfl <;> rcases cases_sign a.right with rfl|rfl <;> norm_num

theorem limits :
    Tendsto (fun n => (offset (P n)-turns (P n)*cStar,
      pitch (P n)^2-cStar^2*(1-turns (P n)^2))) atTop (𝓝 ((0,0) : ℝ × ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,l,k⟩ := frequently_iff_seq_forall.mp h
  obtain ⟨ψ,_,σ,τ,a⟩ := (g.sub l).signed
  have u := a.transverse.sub_const ((σ-τ)/2*cStar)
  rw [sub_self] at u
  have b := (a.speed.pow 2).sub_const (cStar^2*(1-((σ-τ)/2)^2))
  rw [show (-((σ+τ)/2)*cStar)^2-cStar^2*(1-((σ-τ)/2)^2)=0 by
    linear_combination cStar^2/2*a.left+cStar^2/2*a.right] at b
  obtain ⟨n,v,w⟩ := (a.count.and (Metric.tendsto_nhds.mp (u.prodMk_nhds b) ε e)).exists
  apply k (ψ n)
  simp only [Function.comp_def] at v w
  rwa [v]

theorem offset_law :
    Tendsto (fun n => offset (P n)-turns (P n)*cStar) atTop (𝓝 0) :=
  by
    have k := (continuous_fst.tendsto _).comp g.limits
    simp only [Function.comp_def] at k
    exact k

theorem pitch_law :
    Tendsto (fun n => pitch (P n)^2-cStar^2*(1-turns (P n)^2)) atTop (𝓝 0) :=
  by
    have k := (continuous_snd.tendsto _).comp g.limits
    simp only [Function.comp_def] at k
    exact k

end Vanishing

end

/-! ## Turning-number rigidity for vanishing physical excess and bounded logarithmic quotient -/

section
variable {P : ℕ → Profile} {σ τ β : ℝ}

namespace Vanishing
variable (g : Vanishing P)
include g

theorem genuine : ∀ᶠ n in atTop, (P n).rotation=0 → (P n).b≠0 := by
  filter_upwards [g.pitch_law.eventually_const_lt (neg_lt_zero.mpr cStar_sq)] with n h j k
  simp only [turns,j,zero_div,pitch,k,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0),
    sub_zero,mul_one,zero_sub] at h
  exact lt_irrefl _ h

end Vanishing

/-- Formula (3) for the actual turn along the given closed period.
No hypothesis fixing either departure sign is needed. -/
theorem winding_law (i : Tendsto (fun n => (P n).A) atTop atTop)
    (l : Tendsto (fun n => (P n).c.period-minLength*(P n).A) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (P n).rotation/(2*π) ∈ ({-1,0,1} : Set ℝ)) ∧
    Tendsto (fun n => (π*(P n).b/4*(P n).A^((2:ℝ)/3))^2 -
      cStar^2*(1-((P n).rotation/(2*π))^2)) atTop (𝓝 0) ∧
    Tendsto (fun n => (initial (P n)).im*(P n).A^((2:ℝ)/3) -
      (P n).rotation/(2*π)*cStar) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (P n).rotation=0 → (P n).b≠0) := by
  have g : Vanishing P := ⟨i,l⟩
  exact ⟨g.three,g.pitch_law,g.offset_law,g.genuine⟩

theorem bounded_winding (i : Tendsto (fun n => (P n).A) atTop atTop)
    (l : ∀ᶠ n in atTop, ratio (P n)≤β) :
    (∀ᶠ n in atTop, turns (P n) ∈ ({-1,0,1} : Set ℝ)) ∧
    Tendsto (fun n => pitch (P n)^2-cStar^2*(1-turns (P n)^2)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (P n).rotation=0 → (P n).b≠0) := by
  have g := vanishing_of_upper i l
  exact ⟨g.three,g.pitch_law,g.genuine⟩

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Winding.matched
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.signed
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.three
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.offset_law
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.pitch_law
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.genuine
#print axioms ClosedSimilarity.Limits.Excess.winding_law
#print axioms ClosedSimilarity.Limits.Excess.bounded_winding
