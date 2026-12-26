import SolitonClassification.NearMinimum.FirstRadialSection

/-! # Uniform radial control and signed cuts on both sides -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

theorem Side.extract (g : Side P Y W y i f v σ)
    (a : ∀ᶠ n in atTop, u n ∈ Icc start (f n)) :
    ∃ w : Vector4, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => sample (P (φ n)) e (u (φ n))) atTop (𝓝 w) := by
  have m : ∀ᶠ n in atTop, sample (P n) e (u n) ∈ Metric.closedBall Spiral.axis ρ := by
    filter_upwards [a,g.last.track.hit] with n l b
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact b.closed l
  obtain ⟨w,_,φ,l,j⟩ := (isCompact_closedBall _ _).tendsto_subseq' m.frequently
  exact ⟨w,φ,l,j⟩

theorem Side.before (g : Side P Y W y i f v σ)
    (b : ∀ᶠ n in atTop, u n≤f n) (a : Tendsto u atTop (𝓝 0))
    (h : Tendsto (fun n => sample (P n) e (u n)) atTop (𝓝 w)) :
    Before (endArc P e i) (ρ/2) f v u w :=
  ⟨g.last.track.toMarked,b,a,h⟩

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem inlet (h : Tendsto (fun n => sample (P n) e (u n)) atTop (𝓝 w)) :
    Inlet q (Excess.flip σ w) := by
  have a := terminal d.center i d.approach h
  have k := ((coord_cont.tendsto _).comp a).abs
  have l : |coord w|=q :=
    tendsto_nhds_unique k (tendsto_const_nhds.congr'
      (d.cut.mono fun _ z => z.at_end.symm))
  have c : w≠Spiral.axis := by
    intro b
    simp [b,coord,Spiral.axis] at l
    exact d.level.ne l
  have m := d.toSide.before (d.between.mono fun _ j => j.2) d.approach h
  obtain ⟨r,u⟩ := (m.inherits d.last.sign c).inlet
  have b := (inlet_data u).2.2.2.2.2
  rw [coord_flip] at b
  have w₀ := congrArg abs b
  rw [abs_mul,show |σ|=1 by rw [←Real.sqrt_sq_eq_abs,d.last.sign.sq,Real.sqrt_one],
    one_mul,l,abs_of_pos u.pos] at w₀
  rwa [w₀]

end Selected
end Radial

end

/-! ## Full convergence at the radial cut and its exact signed value -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

theorem flip_inj (b : σ^2=1) : Function.Injective (Excess.flip σ) := by
  have h (p : Vector4) : Excess.flip σ (Excess.flip σ p)=p := by
    funext j
    fin_cases j <;> simp [Excess.flip,←mul_assoc,←sq,b]
  exact Function.LeftInverse.injective h

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem limit :
    ∃ w, Inlet q (Excess.flip σ w) ∧ Tendsto (fun n => sample (P n) e (u n)) atTop (𝓝 w) := by
  obtain ⟨z,j,l,h⟩ := d.toSide.extract d.between
  have k := (d.sub l.tendsto_atTop).inlet h
  refine ⟨z,k,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε a
  by_contra b
  rw [not_eventually] at b
  obtain ⟨φ,c,v⟩ := frequently_iff_seq_forall.mp b
  let m := d.sub c
  obtain ⟨w,r,i,g⟩ := m.toSide.extract m.between
  have x := (m.sub i.tendsto_atTop).inlet g
  have y := flip_inj d.last.sign.sq (x.unique k)
  rw [y] at g
  obtain ⟨n,s⟩ := (Metric.tendsto_nhds.mp g ε a).exists
  exact v (r n) s

theorem signed :
    ∀ᶠ n in atTop, coord (read (P n) (y n) e (u n))=σ*q := by
  obtain ⟨w,m,a⟩ := d.limit
  have l := (coord_cont.tendsto _).comp (terminal d.center i d.approach a)
  have h := (inlet_data m).2.2.2.2.2
  rw [coord_flip] at h
  filter_upwards [d.cut,(l.const_mul σ).eventually_const_lt (d.level.trans_eq h.symm)]
    with n k b
  change 0 < σ*coord (read (P n) (y n) e (u n)) at b
  have s : |coord (read (P n) (y n) e (u n))|=q := k.at_end
  rcases cases_sign d.last.sign.sq with rfl|rfl
  · rw [one_mul] at b ⊢
    rwa [abs_of_pos b] at s
  rw [neg_one_mul,neg_pos] at b
  rw [neg_one_mul,←s,abs_of_neg b,neg_neg]

end Selected
end Radial

end

/-! ## A linear bound through the transition to the first radial section -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem bound_near (l : Tendsto r atTop (𝓝 0)) (j : ∀ n, r n ∈ Icc start (u n)) :
    ∀ᶠ n in atTop, ‖read (P n) (y n) e (r n)-
      reference (run (P n) (y n) e (r n))‖<2*q := by
  have a : ∀ᶠ n in atTop, r n∈Icc start (f n) :=
    d.between.mono fun n b => ⟨(j n).1,(j n).2.trans b.2⟩
  have c : ∀ᶠ n in atTop, |coord (read (P n) (y n) e (r n))|≤q := by
    filter_upwards [d.cut] with n k
    apply k.bound
    have b := (increasing (P n) i (y n)).monotone
    exact ⟨(radial_start i (d.center.mark n).1).trans (b (j n).1),b (j n).2⟩
  by_contra! h
  obtain ⟨φ,b,v₀⟩ := frequently_iff_seq_forall.mp h
  obtain ⟨w,ψ,k,g⟩ := (d.toSide.sub b).extract (u:=r ∘ φ) (b.eventually a)
  have m := b.comp k.tendsto_atTop
  have z := l.comp m
  have x := d.toSide.sub m
  have y₀ := x.before (u:=r ∘ (φ ∘ ψ)) (m.eventually (a.mono fun _ v => v.2)) z g
  have t := terminal x.center i z g
  have u₀ : |coord w|≤q := le_of_tendsto ((coord_cont.tendsto _).comp t).abs
    (m.eventually c)
  have b₀ := (t.sub (reference_end (run_top x.center i z (by norm_num)))).norm
  obtain ⟨n,h₀⟩ := (b₀.eventually_lt_const (((calm_bound y₀.calm).trans u₀).trans_lt
    (by linarith only [d.level] : q<2*q))).exists
  exact h₀.not_ge (v₀ (ψ n))

theorem bound_overlap :
    ∀ᶠ n in atTop, ∀ t∈Icc start (u n), ‖read (P n) (y n) e t-
      reference (run (P n) (y n) e t)‖<2*q := by
  apply on_intervals tendsto_const_nhds d.approach
  intro φ b t j r m h
  rcases j.2.eq_or_lt with l|l
  · subst t
    exact (d.sub b).bound_near h m
  have a := d.center.sub b
  have k := incoming a i h ⟨j.1,l⟩
  have c := reference_end (run_top a i h (start_big.trans_le j.1))
  have s := (k.sub c).norm
  rw [sub_self,norm_zero] at s
  exact s.eventually_lt_const (by linarith only [d.level])

end Selected
end Radial

end

/-! ## Physical cut theorem with an explicit constant throughout the radial interval -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

structure Result (P : ℕ → Profile) (y : ℕ → ℝ) (e σ q : ℝ) (r : ℕ → ℝ) : Prop where
  first : ∀ᶠ n in atTop, Cut (P n) (y n) e q (r n)
  factor : Tendsto (fun n => r n/(D*(P n).A)) atTop (𝓝 1)
  terminal : ∀ᶠ n in atTop, coord (scaled (P n) (y n) e (r n))=σ*q
  uniform : ∀ᶠ n in atTop, ∀ s∈Icc 0 (r n),
    ‖scaled (P n) (y n) e s-reference s‖<2*q
  limit : ∃ w, Inlet q (Excess.flip σ w) ∧
    Tendsto (fun n => scaled (P n) (y n) e (r n)) atTop (𝓝 w)

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem bound :
    ∀ᶠ n in atTop, ∀ s∈Icc 0 (run (P n) (y n) e (u n)),
      ‖scaled (P n) (y n) e s-reference s‖<2*q := by
  filter_upwards [d.bound_overlap,core_uniform d.center i
    (show 0<2*q by linarith only [d.level])] with n k m s j
  rcases le_total s (run (P n) (y n) e start) with a|a
  · exact m s j.1 (early i (d.center.mark n).1 ⟨j.1,a⟩)
  obtain ⟨t,h,rfl⟩ := clock_range _ i _ a j.2
  exact k _ h

theorem result : Result P y e σ q (fun n => run (P n) (y n) e (u n)) := by
  obtain ⟨w,k,h⟩ := d.limit
  exact ⟨d.cut,d.factor,d.signed,d.bound,w,k,terminal d.center i d.approach h⟩

end Selected

theorem Side.section_data (g : Side P Y W y i f v σ) (a : 0<q) (b : q<ρ) :
    ∃ r, Result P y e σ q r := by
  obtain ⟨u,k⟩ := g.select a b
  exact ⟨_,k.result⟩
end Radial

end

/-! ## Common subsequence for the central mark, both outward cuts and the winding -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

structure Pair (P : ℕ → Profile) (Y W : ℝ → ℂ) (y f r : ℕ → ℝ)
    (v w : Vector4) (σ τ : ℝ) : Prop where
  left : Side P Y W y (e:=1) (by norm_num) f v σ
  right : Side P Y W y (e:= -1) (by norm_num) r w τ

variable {j : ℕ → ℝ}

theorem Pair.sub (b : Pair P Y W y f r v w σ τ) (k : Tendsto φ atTop atTop) :
    Pair (P ∘ φ) Y W (y ∘ φ) (f ∘ φ) (r ∘ φ) v w σ τ :=
  ⟨b.left.sub k,b.right.sub k⟩

theorem Pair.choice (b : Pair P Y W y f r v w σ τ) : TurnChoice P σ τ := by
  refine ⟨matched b.left.last b.right.last,?_⟩
  filter_upwards [turn b.left.center.small b.left.last b.right.last] with n h
  rw [turns,h]
  have i := pi_pos
  field_simp

theorem marked (a : Vanishing P) (h : Short P Y W) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, MarkedReturn (P ∘ φ) Y W y := by
  obtain ⟨N,j⟩ := (exists_mark a h).exists_forall_of_atTop
  let φ := fun n => n+N
  have i : StrictMono φ := fun _ _ g => Nat.add_lt_add_right g _
  choose y w using fun n => j (φ n) (Nat.le_add_left _ _)
  exact ⟨φ,i,y,a.sub i.tendsto_atTop,h.sub i.tendsto_atTop,w⟩

theorem both (g : Vanishing P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W y f r v w σ τ, Pair (P ∘ φ) Y W y f r v w σ τ := by
  have a := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp g.high).congr
    (fun n => (P n).A_sq)
  obtain ⟨φ,b,Y,W,h⟩ := Profile.compact (p:=P) a
  have k : Short (P ∘ φ) Y W := ⟨h,g.critical.leading.comp b.tendsto_atTop⟩
  obtain ⟨j,l,y,m⟩ := marked (g.sub b.tendsto_atTop) k
  obtain ⟨u,c,f,v,σ,d⟩ := selectEnd m.short (e:=1) (by norm_num)
  obtain ⟨r,z,f',w,τ,t⟩ := selectEnd d.short (e:= -1) (by norm_num)
  have s := m.sub (c.tendsto_atTop.comp z.tendsto_atTop)
  exact ⟨_,((b.comp l).comp c).comp z,_,_,_,_,_,_,_,_,_,⟨s,d.sub z.tendsto_atTop⟩,s,t⟩

/-- The cut statement (2), with q equal to three times the level of
the averaged coordinate. The subsequence and the signs are independent
of that level. -/
theorem radial_cuts (g : Vanishing P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W y σ τ,
      MarkedReturn (P ∘ φ) Y W y ∧ TurnChoice (P ∘ φ) σ τ ∧
      ∀ q, 0<q → q<ρ →
        ∃ r l, Result (P ∘ φ) y 1 σ q r ∧ Result (P ∘ φ) y (-1) τ q l := by
  obtain ⟨φ,h,Y,W,y,f,r,v,w,σ,τ,k⟩ := both g
  refine ⟨φ,h,Y,W,y,σ,τ,k.left.center,k.choice,fun q a b => ?_⟩
  obtain ⟨u,m⟩ := k.left.section_data a b
  obtain ⟨t,z⟩ := k.right.section_data a b
  exact ⟨u,t,m,z⟩

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Side.extract
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.inlet
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.signed
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.bound_near
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.bound_overlap
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Side.section_data
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Pair.choice
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.both
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.radial_cuts
