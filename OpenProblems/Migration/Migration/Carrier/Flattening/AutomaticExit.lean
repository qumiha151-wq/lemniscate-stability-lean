import Migration.Carrier.Flattening.ReciprocalFlow
import Migration.Carrier.AffineCell.GlobalRelease
import Migration.Carrier.NormalFlow.SingleSwitch

/-! # A common affine relaxation for all immersed periodic terminal phases -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening

section
open AffineCell Macroscopic Comparison NormalFlow Departure
variable {Z X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {B : Branch} {A : Run step}
  {z ν ζ : ℂ} {s t d α S L H : ℝ}

/-- Extend the slope of the actual forward cell in reciprocal time. -/
def trace (Z : ℝ → ℝ → ℂ) (p : ℝ × ℝ) :=
  if 0 < p.1 then deriv (Z p.1⁻¹) p.2 else (drift:ℂ)

theorem trace_cycle (c : Forward Z) : Function.Periodic (trace Z) (0,2*π) := by
  rintro ⟨s,x⟩
  simp only [trace,Prod.mk_add_mk,add_zero]
  split
  · rw [← deriv_comp_add_const,
      show (fun u => Z s⁻¹ (u+2*π)) = fun u => Z s⁻¹ u + (step:ℂ) from funext (c.advance _),
      deriv_add_const]
  rfl

theorem slope_smooth (c : ContDiff ℝ ∞ (Function.uncurry Z)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (Z p.1) p.2) := by
  have e (p : ℝ × ℝ) : deriv (Z p.1) p.2 = fderiv ℝ (Function.uncurry Z) p (0,1) :=
    by
      rcases p with ⟨s,x⟩
      have d := (c.differentiable (by simp) (s,x)).hasFDerivAt
      have w := d.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))
      exact w.deriv
  simp only [e]
  exact (c.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem trace_regular (c : ContDiff ℝ ∞ (Function.uncurry Z))
    (m : ∀ t ≥ 2, Z t = A.curve z t) : ContDiff ℝ ∞ (trace Z) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨s,x⟩
  rcases lt_or_ge 0 s with u|u
  · have r : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (w.1⁻¹,w.2)) (s,x) :=
      (contDiffAt_fst.inv u.ne').prodMk contDiffAt_snd
    apply ((slope_smooth c).contDiffAt.comp (s,x) r).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds u)] with p l
    exact if_pos l
  have h : s < (2:ℝ)⁻¹ := u.trans_lt (by positivity)
  apply (joint_vector A).contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with p l
  simp only [trace,Function.uncurry]
  split
  · next b =>
    rw [m _ ((le_inv_comm₀ (by norm_num) b).mpr l.le),(A.curve_d z _ _).deriv,
      vector_eq A b]
  next b => exact (vector_end A (le_of_not_gt b) _).symm

theorem slope_tail (c : Forward Z) (k : ContDiff ℝ ∞ (Function.uncurry Z))
    (m : ∀ t ≥ 2, Z t = A.curve z t) : SlopeTail Z (Segment.quotient (trace Z)) := by
  have h (p : ℝ × ℝ) : Segment.Good (trace Z) p := fun _ _ => (trace_regular k m).contDiffAt
  refine ⟨fun s _ x => (h (s,x)).smooth,fun s x => ?_,fun t i x => ?_⟩
  · simpa only [Prod.mk_add_mk,add_zero] using Release.shift_quotient (trace_cycle c) (s,x)
  have e := (h (t⁻¹,x)).factor
  simpa only [trace,if_pos (inv_pos.mpr i),if_neg (lt_irrefl (0:ℝ)),inv_inv,
    Complex.real_smul,Complex.ofReal_inv] using e

end

/-! ## The affine cell input is automatic for all immersed periodic phases -/

section
open AffineCell Macroscopic Comparison NormalFlow Departure
variable {Z X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {B : Branch} {A : Run step}
  {z ν ζ : ℂ} {s t d α S L H : ℝ}

/-- The continuation is chosen before the slow phase and the winding number. -/
theorem coupled_exit (k : B.Matches d) :
    ∃ Z : ℝ → ℝ → ℂ, Forward Z ∧ Z 0 = B.trajectory (B.cut d) 0 ∧
      ∀ γ : ℝ → ℂ, Phase γ → Relaxation γ Z ∧
        ∃ C ≥ 0, ∀ t ≥ 1, Fast γ Z t (t⁻¹*C) := by
  obtain ⟨Z,A,w,e,m,h,_⟩ := branch_forward k
  have p := slope_tail w h m
  exact ⟨Z,w,e,fun _ v => ⟨tail_relaxes v w p,fast_bound v w p⟩⟩

theorem every_cut (k : B.Matches d) (v : Phase γ) : Releases γ B d := by
  obtain ⟨Z,w,e,p⟩ := coupled_exit k
  exact ⟨Z,w,e,(p γ v).1⟩

theorem simultaneous (j : ℕ) :
    ∃ B : Branch, B.j = j ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ γ, Phase γ → Releases γ B d := by
  obtain ⟨D,r,w,_⟩ := Branch.normalized_branch j
  exact ⟨D,r,w.mono fun _ k _ => every_cut k⟩

/-- The microscopic hypothesis in the switch theorem holds for every
smooth, periodic immersed terminal curve. -/
theorem cell_exit (v : Phase γ) : CellExit γ := by
  obtain ⟨D,_,u⟩ := simultaneous 0
  exact ⟨D,(u.mono fun _ l => l γ v).frequently⟩

theorem terminal (b : Benchmark S X) (s : 0 < S) : Phase (X 0) := by
  obtain ⟨r,l,m⟩ := b.thick
  have i : (0:ℝ) ∈ Icc 0 (S+r) := ⟨le_rfl,(add_pos s l).le⟩
  exact ⟨Modulation.smooth_slice (m.smooth 0 i),b.cyclic 0,m.regular 0 i⟩

theorem switch_of_curves (h : Shrinking Y ζ) (b : Benchmark S X) (s : 0 < S)
    (e : X 0 = Y 0) (p : ‖ν‖ = 1) (g : Gap.height ν ζ < Gap.bottom ν (X S)) :
    Switch ν ζ Y X S :=
  ⟨h,b,s,e,p,g,by rw [← e]; exact cell_exit (terminal b s)⟩

/-- A sufficient condition stated entirely in terms of two macroscopic
curves, with no further choice of an affine cell. -/
theorem separation (h : Shrinking Y ζ) (b : Benchmark S X) (s : 0 < S)
    (e : X 0 = Y 0) (p : ‖ν‖ = 1) (g : Gap.height ν ζ < Gap.bottom ν (X S))
    (l : 0 < L) (H : ℝ) :
    ∃ T F, Gap.Evolution Gap.freeSpeed T F ∧ Gap.Embedded (F 0) ∧
      Repeat.length (F 0) = L ∧ H < Gap.gap (-Complex.I) (F 0) (F T) ∧
      ∀ x, 0 < (F 0 x).im ∧ (F T x).im < 0 :=
  (switch_of_curves h b s e p g).unbounded l H

end

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.trace_regular
#print axioms MigrationGeometry.Carrier.Flattening.slope_tail
#print axioms MigrationGeometry.Carrier.Flattening.coupled_exit
#print axioms MigrationGeometry.Carrier.Flattening.simultaneous
#print axioms MigrationGeometry.Carrier.Flattening.cell_exit
#print axioms MigrationGeometry.Carrier.Flattening.switch_of_curves
#print axioms MigrationGeometry.Carrier.Flattening.separation
