import Migration.Carrier.NormalFlow.PureEvolution

/-! # One phase switch and one affine cell for every gap and length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace NormalFlow

section
open Smoothing ArcGauge Evolution
variable {a b c t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}


open Junction RestartDuhamel MaterialGauge
variable {ν : ℂ} {B ε δ A T R L : ℝ}


open Modulation Orbit Macroscopic Departure
variable {α S : ℝ} {D : Branch} {ζ : ℂ}

/-- A compact phase segment before a proposed switch. The first
observation is strictly inside the interval of the phase law. -/
def History (Y : ℝ → ℝ → ℂ) (α : ℝ) :=
  ∃ A ε, 0 < ε ∧ RegularOn Y (Icc (A-ε) (0+ε)) ∧ Modulation.Cyclic Y ∧
    Follows Y (Icc A 0) ∧ PhaseSimple Y A 0 ∧ α ∈ Ioo A 0

/-- This hypothesis concerns a single affine cell, independently of
the number of cells in the final closed solution. -/
def CellExit (γ : ℝ → ℂ) :=
  ∃ D : Branch, ∃ᶠ d in 𝓝[>] (0:ℝ), Releases γ D d

def Achieved (ν : ℂ) (B : ℝ) :=
  ∃ T F m δ, 0 < δ ∧ Gap.Evolution Gap.freeSpeed T F ∧
    Gap.Window ν m B δ (F 0) (F T)

theorem from_history (h : History Y α) (s : 0 < S) (b : Benchmark S X) (e : X 0 = Y 0)
    (p : ‖ν‖ = 1)
    (g : B * (Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S))
    (o : CellExit (Y 0)) (r : 0 < ε) :
    ∃ T F m δ, 0 < δ ∧ Gap.Evolution Gap.freeSpeed T F ∧
      Gap.Window ν m B δ (F 0) (F T) ∧
      |Repeat.length (F 0) - Repeat.length (Y α)/drift| < ε := by
  obtain ⟨A,ρ,k,j,y,m,q,i⟩ := h
  obtain ⟨D,z⟩ := o
  obtain ⟨I,v,u⟩ := free_passages D k (i.1.trans i.2) j y m q s b e i p g z
  obtain ⟨n,⟨a,c,H,f,d⟩,l⟩ := (v.and (Metric.tendsto_nhds.mp u (ε/2) (half_pos r))).exists
  obtain ⟨T,F,m,δ,t,w,x,k,_⟩ := normal_passage d (half_pos r)
  rw [f,← Real.dist_eq] at k
  refine ⟨T,F,m,δ,t,w,x,?_⟩
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_triangle _ (Repeat.length (I n)) _) (by linarith)

theorem compact_criterion (h : History Y α) (s : 0 < S) (b : Benchmark S X)
    (e : X 0 = Y 0) (p : ‖ν‖ = 1)
    (g : B * (Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S))
    (o : CellExit (Y 0)) : Achieved ν B := by
  obtain ⟨T,F,m,δ,t,w,x,_⟩ := from_history h s b e p g o zero_lt_one
  exact ⟨T,F,m,δ,t,w,x⟩

theorem Achieved.prescribe (h : Achieved ν B) (k : 0 ≤ B) (l : 0 < L) :
    ∃ T F, Gap.Evolution Gap.freeSpeed T F ∧ Gap.Embedded (F 0) ∧
      Repeat.length (F 0) = L ∧ B * L < Gap.gap (-Complex.I) (F 0) (F T) ∧
      ∀ x, 0 < (F 0 x).im ∧ (F T x).im < -(B*L) ∧ (F T x).im < 0 := by
  obtain ⟨_,_,_,_,p,e,w⟩ := h
  exact Gap.free_prescribe e w k p.le l

end

/-! ## One switch suffices for arbitrarily large separation at fixed length -/

section
open Smoothing ArcGauge Evolution
variable {a b c t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}


open Junction RestartDuhamel MaterialGauge
variable {ν : ℂ} {B ε δ A T R L : ℝ}


open Modulation Orbit Macroscopic Departure
variable {α S : ℝ} {D : Branch} {ζ : ℂ}

theorem top_bound (p : ‖ν‖ = 1) (h : ContDiff ℝ 1 γ) :
    Gap.top ν γ ≤ Gap.height ν (γ 0) + Repeat.length γ := by
  obtain ⟨x,k,q⟩ := (Gap.has_top ν h.continuous).1
  have c := h.continuous_deriv le_rfl
  have w := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=x)
    (fun t _ => (h.differentiable (by decide) t).hasDerivAt) (c.intervalIntegrable _ _)
  have v : dist (γ x) (γ 0) ≤ Repeat.length γ := by
    rw [dist_eq_norm,← w]
    exact (intervalIntegral.norm_integral_le_integral_norm k.1).trans
      (intervalIntegral.integral_mono_interval le_rfl k.1 k.2
        (Eventually.of_forall fun _ => norm_nonneg _) (c.norm.intervalIntegrable _ _))
  rw [q]
  linarith [(abs_le.mp ((Gap.lip p (γ x) (γ 0)).trans v)).2]

theorem History.regular (h : History Y α) : ContDiff ℝ 1 (Y α) := by
  obtain ⟨A,r,u,p,_,_,_,k⟩ := h
  exact (smooth_slice (p.smooth _ ⟨(sub_le_self A u.le).trans k.1.le,
    k.2.le.trans (le_add_of_nonneg_right u.le)⟩)).of_le (by decide)

/-- A single switch suffices for every ratio. There is no restriction
on whether the shrinking end in the phase clock is finite. -/
structure Shrinking (Y : ℝ → ℝ → ℂ) (ζ : ℂ) : Prop where
  approach : ∃ l : Filter ℝ, l.NeBot ∧ (∀ᶠ α in l, History Y α) ∧
    Tendsto (fun α => Repeat.length (Y α)) l (𝓝 0) ∧ Tendsto (fun α => Y α 0) l (𝓝 ζ)

theorem Shrinking.choose (d : Shrinking Y ζ) (p : ‖ν‖ = 1)
    (e : Gap.height ν ζ < Gap.bottom ν γ) (B : ℝ) :
    ∃ α, History Y α ∧ B * (Repeat.length (Y α)/drift) < Gap.gap ν (Y α) γ := by
  obtain ⟨⟨l,k,h,u,v⟩⟩ := d
  let _ : l.NeBot := k
  have a : Tendsto (fun t => Gap.height ν (Y t 0)) l (𝓝 (Gap.height ν ζ)) :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp v
  have b := ((u.div_const drift).const_mul B).add (a.add u)
  rw [zero_div,mul_zero,zero_add,add_zero] at b
  obtain ⟨α,g,o⟩ := (h.and (b.eventually (gt_mem_nhds e))).exists
  refine ⟨α,g,?_⟩
  rw [Gap.gap]
  linarith [top_bound p g.regular]

/-- The remaining inputs are independent of the requested length ratio. -/
structure Switch (ν : ℂ) (ζ : ℂ) (Y X : ℝ → ℝ → ℂ) (S : ℝ) : Prop where
  shrink : Shrinking Y ζ
  ordinary : Benchmark S X
  duration : 0 < S
  start : X 0 = Y 0
  unit : ‖ν‖ = 1
  above : Gap.height ν ζ < Gap.bottom ν (X S)
  cell : CellExit (Y 0)

theorem Switch.crossing (d : Switch ν ζ Y X S) (B : ℝ) : Achieved ν B := by
  obtain ⟨_,h,g⟩ := d.shrink.choose d.unit d.above B
  exact compact_criterion h d.duration d.ordinary d.start d.unit g d.cell

theorem Switch.unbounded (d : Switch ν ζ Y X S) (l : 0 < L) (H : ℝ) :
    ∃ T F, Gap.Evolution Gap.freeSpeed T F ∧ Gap.Embedded (F 0) ∧
      Repeat.length (F 0) = L ∧ H < Gap.gap (-Complex.I) (F 0) (F T) ∧
      ∀ x, 0 < (F 0 x).im ∧ (F T x).im < 0 := by
  apply Gap.unbounded_at_length l _ H
  intro B _
  obtain ⟨T,F,m,δ,p,e,w⟩ := d.crossing B
  exact ⟨T,F,ν,m,δ,p.le,e,w⟩

end

end NormalFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.NormalFlow.from_history
#print axioms MigrationGeometry.Carrier.NormalFlow.Achieved.prescribe
#print axioms MigrationGeometry.Carrier.NormalFlow.Shrinking.choose
#print axioms MigrationGeometry.Carrier.NormalFlow.Switch.crossing
#print axioms MigrationGeometry.Carrier.NormalFlow.Switch.unbounded
