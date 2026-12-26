import SolitonClassification.NearMinimum.EarlierOrbit

/-! # Intrinsic first sections and their physical outward distances -/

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

structure Side (P : ℕ → Profile) (Y W : ℝ → ℂ) (y : ℕ → ℝ) {e : ℝ} (i : e^2=1)
    (f : ℕ → ℝ) (v : Vector4) (σ : ℝ) : Prop where
  center : MarkedReturn P Y W y
  last : EndData P Y W i f v σ

namespace Side
variable (g : Side P Y W y i f v σ)
include g

theorem sub (h : Tendsto φ atTop atTop) :
    Side (P ∘ φ) Y W (y ∘ φ) i (f ∘ φ) v σ :=
  ⟨g.center.sub h,g.last.sub h⟩

theorem sphere : ‖v-Spiral.axis‖=ρ := by
  apply tendsto_nhds_unique (g.last.track.seed.sub_const Spiral.axis).norm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [g.last.track.hit] with n h
  exact h.onSphere.symm

theorem terminal_big (j : q<ρ) :
    ∀ᶠ n in atTop, q<σ*coord (read (P n) (y n) e (f n)) := by
  have a := terminal g.center i g.last.track.center g.last.track.seed
  have b := ((coord_cont.tendsto _).comp a).const_mul σ
  exact b.eventually_const_lt (j.trans_le (g.sphere.ge.trans (signed_bound g.last.sign)))

theorem interior_small (h : 0<q) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 (run (P n) (y n) e start),
      |coord (scaled (P n) (y n) e s)|<q := by
  filter_upwards [core_uniform g.center i (show 0<q/3 by positivity)] with n k s j
  have a := k s j.1 (early i (g.center.mark n).1 j)
  exact (coord_size _ (s/(1+s))).trans_lt (by unfold reference at a;linarith only [a])

end Side
end Radial

end

/-! ## A first section defined intrinsically by physical length -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

structure Cut (p : Profile) (x e q R : ℝ) : Prop where
  pos : 0<R
  at_end : |coord (scaled p x e R)|=q
  prior : ∀ s∈Ico 0 R, |coord (scaled p x e s)|<q

theorem Cut.bound (h : Cut p x e q R) (j : t∈Icc 0 R) : |coord (scaled p x e t)|≤q := by
  rcases j.2.eq_or_lt with rfl|a
  · exact h.at_end.le
  exact (h.prior t ⟨j.1,a⟩).le

theorem Cut.unique (h : Cut p x e q R) (k : Cut p x e q t) : R=t := by
  rcases lt_trichotomy R t with a|a|a
  · exact False.elim (h.at_end.not_lt (k.prior _ ⟨h.pos.le,a⟩))
  · exact a
  exact False.elim (k.at_end.not_lt (h.prior _ ⟨k.pos.le,a⟩))

theorem scaled_cont (p : Profile) (x e : ℝ) : ContinuousOn (scaled p x e) (Ici 0) := by
  intro s j
  have b : Continuous (base x e) := by unfold base;fun_prop
  have u := ((shrink_cont j).const_mul e).prodMk_nhds
    (((jet_solves p).cont.comp b).continuousAt (x:=s))
  exact (scale_continuous.continuousAt.comp u).continuousWithinAt

theorem section_exists (a : 0≤t) (b : |coord (scaled p x e 0)|<q)
    (k : q < |coord (scaled p x e t)|) : ∃ R≤t, Cut p x e q R := by
  let H := fun s => |coord (scaled p x e s)|
  have c : ContinuousOn H (Icc 0 t) :=
    (coord_cont.comp_continuousOn ((scaled_cont p x e).mono Icc_subset_Ici_self)).abs
  have m := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq c (continuousOn_const (c:=q))) (fun _ i => i.1)
  obtain ⟨w,l,g⟩ := intermediate_value_Icc a c ⟨b.le,k.le⟩
  obtain ⟨R,⟨r,v⟩,h⟩ := m.exists_isLeast ⟨w,l,g⟩
  refine ⟨R,r.2,r.1.lt_of_ne (by intro j;subst R;exact b.ne v),v,?_⟩
  intro s j
  by_contra! f
  obtain ⟨z,hz,u⟩ := intermediate_value_Icc j.1 (c.mono (Icc_subset_Icc_right (j.2.le.trans r.2)))
    (show q∈Icc (H 0) (H s) from ⟨b.le,f⟩)
  exact (hz.2.trans_lt j.2).not_ge (h ⟨⟨hz.1,hz.2.trans (j.2.le.trans r.2)⟩,u⟩)

end Radial

end

/-! ## Locating the first section on the overlap of the two clocks -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

theorem run_cont (p : Profile) (x e : ℝ) : Continuous (run p x e) := by
  unfold run site clock Profile.arcAt parameter
  fun_prop

theorem clock_range (p : Profile) (i : e^2=1) (x : ℝ)
    (m : run p x e start≤R) (n : R≤run p x e t) :
    ∃ s∈Icc start t, run p x e s=R :=
  intermediate_value_Icc ((increasing p i x).le_iff_le.mp (m.trans n))
    (run_cont p x e).continuousOn ⟨m,n⟩

namespace Side
variable (g : Side P Y W y i f v σ)
include g

theorem exists_cut (a : 0<q) (b : q<ρ) :
    ∀ᶠ n in atTop, ∃ t∈Icc start (f n),
      Cut (P n) (y n) e q (run (P n) (y n) e t) := by
  filter_upwards [g.last.track.hit,g.interior_small a,g.terminal_big b] with n k j v
  have l := radial_start i (g.center.mark n).1
  have m := (increasing (P n) i (y n)).monotone k.interval.1
  have c : q < |coord (read (P n) (y n) e (f n))| := by
    rcases cases_sign g.last.sign.sq with u|u
    · rw [u,one_mul] at v;exact v.trans_le (le_abs_self _)
    rw [u,neg_one_mul] at v
    exact v.trans_le (neg_le_abs _)
  obtain ⟨R,h,w⟩ := section_exists (l.trans m) (j 0 (left_mem_Icc.mpr l)) c
  have z : run (P n) (y n) e start≤R := by
    by_contra! y
    exact w.at_end.not_lt (j _ ⟨w.pos.le,y.le⟩)
  obtain ⟨s,u,d⟩ := clock_range (P n) i _ z h
  exact ⟨s,u,d.symm ▸ w⟩

theorem pick (a : 0<q) (b : q<ρ) :
    ∃ u : ℕ → ℝ, ∀ᶠ n in atTop, u n∈Icc start (f n) ∧
      Cut (P n) (y n) e q (run (P n) (y n) e (u n)) := by
  obtain ⟨N,h⟩ := (g.exists_cut a b).exists_forall_of_atTop
  choose! u k m using h
  exact ⟨u,eventually_atTop.mpr ⟨N,fun n i => ⟨k n i,m n i⟩⟩⟩

end Side
end Radial

end

/-! ## The chosen physical cut is asymptotically at radius D times the amplitude -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

structure Selected (P : ℕ → Profile) (Y W : ℝ → ℂ) (y : ℕ → ℝ) {e : ℝ}
    (i : e^2=1) (f : ℕ → ℝ) (v : Vector4) (σ q : ℝ) (u : ℕ → ℝ) : Prop
    extends Side P Y W y i f v σ where
  level : 0<q
  between : ∀ᶠ n in atTop, u n∈Icc start (f n)
  cut : ∀ᶠ n in atTop, Cut (P n) (y n) e q (run (P n) (y n) e (u n))

theorem Side.select (g : Side P Y W y i f v σ) (a : 0<q) (b : q<ρ) :
    ∃ u, Selected P Y W y i f v σ q u := by
  obtain ⟨u,j⟩ := g.pick a b
  exact ⟨u,g,a,j.mono (fun _ h => h.1),j.mono (fun _ h => h.2)⟩

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem sub (k : Tendsto φ atTop atTop) :
    Selected (P ∘ φ) Y W (y ∘ φ) i (f ∘ φ) v σ q (u ∘ φ) :=
  ⟨d.toSide.sub k,d.level,k.eventually d.between,k.eventually d.cut⟩

theorem approach : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε l
  have b : ∀ᶠ n in atTop, ∀ t∈Icc start (f n),
      |coord (read (P n) (y n) e t)|=q → dist t 0<ε := by
    apply on_intervals tendsto_const_nhds d.last.track.center
    intro φ k t j r _ m
    rcases j.2.eq_or_lt with a|a
    · subst t
      exact (Metric.tendsto_nhds.mp m ε l).mono fun _ z _ => z
    have z := incoming (d.center.sub k) i m ⟨j.1,a⟩
    have h := ((coord_cont.tendsto _).comp z).abs
    rw [show coord Spiral.axis=0 by simp [coord,Spiral.axis],abs_zero] at h
    exact (h.eventually_lt_const d.level).mono fun _ j e => False.elim (j.ne e)
  filter_upwards [b,d.between,d.cut] with n j k m
  exact j _ k m.at_end

theorem factor : Tendsto (fun n => run (P n) (y n) e (u n)/(D*(P n).A)) atTop (𝓝 1) := by
  simpa only [add_zero] using run_factor d.center i d.approach

theorem far : Tendsto (fun n => run (P n) (y n) e (u n)) atTop atTop :=
  run_top d.center i d.approach (by norm_num)

end Selected
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Side.terminal_big
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Side.interior_small
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Cut.unique
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.section_exists
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.clock_range
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Side.pick
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Side.select
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.approach
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.factor
