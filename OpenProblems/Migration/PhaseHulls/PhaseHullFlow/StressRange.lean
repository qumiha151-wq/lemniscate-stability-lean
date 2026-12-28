import PhaseHullFlow.PhaseWidth

/-! # Original stress bounds in the limiting phase and in the winding number -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

theorem original_stress (a : Slab p c) (i : t∈Icc 0 T) (x : ℝ) :
    Time.radius (bend (dataAt p t).u x) ((dataAt p t).p x) ∈ Icc c M := by
  refine ⟨?_,(a.trim.interval i x).2⟩
  rw [dataAt,Geometry.radius]
  change c≤‖stress (p.shape.position (max 0 t)) x‖/K^2
  rw [max_eq_right i.1]
  let g := p.shape.regularPositionAt i.1
  obtain ⟨j,w,_⟩ := existsUnique_sub_zsmul_mem_Ico p.shape.period_pos x 0
  rw [zero_add] at w
  have h : Function.Periodic (stress (p.shape.position t)) p.shape.period :=
    stress_periodic g.smooth g.regular g.periodic
  rw [←h.sub_zsmul_eq j]
  exact (le_div_iff₀ (pow_pos p.zoom 2)).mpr (a.floor t i _ (Ico_subset_Icc_self w))

theorem core_stress (a : Slab p d) (u : SmoothStart p) (l : Annular p c)
    (v : Ready K c M) (i : t∈Icc 0 T) (x : ℝ) :
    (axisAt u first l v i).root x^2∈Icc d M := by
  rw [Axis.root,Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact original_stress a i ((path u).index t x)

theorem span_bounds (a : Slab p d) (u : SmoothStart p) (l : Annular p c)
    (v : Ready K c M) (o : Bounds C) (m : M≤C) (y : 1/√c≤C) (i : Icc (0:ℝ) T) :
    (tracking u l v o m y).size i ∈ Icc (d*√d) (M*√M) := by
  let q := tracking u l v o m y
  have h (x) : (q.state i).root x∈Icc (√d) (√M) := by
    have z := original_stress a i.property ((path u).index i ((initialAxis u l v i).label x))
    exact ⟨Real.sqrt_le_sqrt z.1,Real.sqrt_le_sqrt z.2⟩
  have k : q.span i=p.size i := span_eq u l v i
  have j := (q.state i).len
  have f := (q.state i).cr.intervalIntegrable 0 (q.span i) (μ:=volume)
  have b := intervalIntegral.integral_mono_on j.le (f:=fun _ => √d)
    intervalIntegrable_const f (fun x _ => (h x).1)
  have z := intervalIntegral.integral_mono_on j.le (g:=fun _ => √M)
    f intervalIntegrable_const (fun x _ => (h x).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at b z
  have A : q.span i∈Icc d M := k.symm ▸
    (show p.size i∈Icc d M from ⟨a.length _ i.property,(div_le_iff₀ p.zoom).mpr (p.length _ i.property)⟩)
  exact ⟨(mul_le_mul_of_nonneg_right A.1 (Real.sqrt_nonneg _)).trans b,
    z.trans (mul_le_mul_of_nonneg_right A.2 (Real.sqrt_nonneg _))⟩
end Radius

end

/-! ## Period bounds and the actual stress range at active values -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def periodAt (d : ℝ) := mean*(d*√d)

variable (prof : Profile u₁ P τ m₁ X Y) (bounds : ∀ n,Slab (ps n) d)
include prof bounds

theorem period_bounds : P∈Icc (periodAt d) (periodAt M) := by
  choose j h using fun n => (u₁.tracks n).pick
    (Geometry.paid (u₁.smooth n) (u₁.annulus n) (u₁.small n) u₁.rotor u₁.upper u₁.inverse)
  have v := bounded_loss_limit u₁.tracks u₁.rotor u₁.little j h prof.winding
  apply isClosed_Icc.mem_of_tendsto v
  refine Eventually.of_forall fun n => ?_
  have l := span_bounds (bounds n) (u₁.smooth n) (u₁.annulus n) (u₁.small n)
    u₁.rotor u₁.upper u₁.inverse (j n)
  exact ⟨mul_le_mul_of_nonneg_left l.1 cycle.mean_pos.le,mul_le_mul_of_nonneg_left l.2 cycle.mean_pos.le⟩

theorem root_range (i : s∈Icc 0 1) (h : s∈active ps) (x : ℝ) :
    limitRoot m₁ X Y s x^2 ∈ Icc d M := by
  obtain ⟨j,v,D,p⟩ := active_pick i h
  have a := (prof.subsequence v).paired (r₁:=fun _ => s) (D:=D) i (fun _ => i) tendsto_const_nhds p
  have u : limitRoot m₁ X Y s x=limitRoot m₁ X Y s (trim x) := by
    simp only [limitRoot,magnitude,limit1,limit2,clipped,trim_eq (trim_mem x)]
  rw [u]
  have b (n) := core_stress (bounds n) (u₁.smooth n) (u₁.annulus n) (u₁.small n)
    ((ps n).within i) (trim x)
  exact isClosed_Icc.mem_of_tendsto ((a.sample.root.uniform.tendsto_at (trim_mem x)).pow 2)
    (Eventually.of_forall fun n => b (j n))
end Radius

end

/-! ## Exact ellipticity at almost every physical time -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

def band (Z : ℝ → Slice P) (d M t : ℝ) := ∀ x,(Z t).u x^4∈Icc d M

theorem same_length {z q : Slice P}
    (i : z.tangent z.x=q.tangent q.x) (j : z.tangent z.y=q.tangent q.y) (x : ℝ) :
    z.u x^2=q.u x^2 := by
  have v := rad_tangent z x
  rw [i,j,rad_tangent,one_div,one_div] at v
  exact (inv_injective v).symm

variable (prof : Profile u₁ P τ m₁ X Y) (bounds : ∀ n,Slab (ps n) d)
include prof bounds

theorem physical_band (law : Distribution u₁ τ m₁ ν)
    (run : PhysicalPhase ps P K H τ m₁ ρ (inPhase m₁ τ ν X Y X)
      (inPhase m₁ τ ν X Y Y) W₁ W₂ Z) :
    ∀ᵐ t,t∈Ioo 0 T → band Z d M t := by
  filter_upwards [run.select.pull (layer_ae prof law),run.select.pull prof.clock.supported,
    run.rows] with t f l w i x
  have r := w i
  have a := run.select.within i
  have b := f i a r.pos
  have y := root_range prof bounds a.1 (l i r.pos)
  have k := same_length (z:=Z t) (q:=b.slice)
    (r.law.first.slope.symm.trans b.slopes.1) (r.law.second.slope.symm.trans b.slopes.2) x
  rw [show 4=2*2 by decide,pow_mul,k]
  change (rootOn (potential m₁ τ ν X Y (ρ t)) (limitRoot m₁ X Y (ρ t)) x^2)^2∈_
  rw [b.root_sq]
  exact y _
end Radius

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Radius.original_stress
#print axioms MigrationGeometry.PhaseHulls.Radius.core_stress
#print axioms MigrationGeometry.PhaseHulls.Radius.span_bounds
#print axioms MigrationGeometry.PhaseHulls.Radius.period_bounds
#print axioms MigrationGeometry.PhaseHulls.Radius.root_range
#print axioms MigrationGeometry.PhaseHulls.Radius.same_length
#print axioms MigrationGeometry.PhaseHulls.Radius.physical_band
