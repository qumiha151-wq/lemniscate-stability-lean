import Migration.Carrier.AffineCell.SmoothRelease
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Migration.Carrier.Comparison.CellGauge

/-! # A smooth forward cell with the exact initial labels and eventual equal speed -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

variable {η : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ}

def interpolate (f : ℝ → ℝ) (s x : ℝ) := (1-s)*f x + s*x

theorem Chart.interpolate (d : Chart f) (i : s ∈ Icc (0:ℝ) 1) :
    Chart (AffineCell.interpolate f s) := by
  have c (x : ℝ) : HasDerivAt (AffineCell.interpolate f s) ((1-s)*deriv f x+s*1) x :=
    (((d.diff x).hasDerivAt.const_mul (1-s)).add ((hasDerivAt_id' x).const_mul s))
  refine ⟨fun x => (c x).differentiableAt,fun x => ?_,fun x => ?_⟩
  · rw [(c x).deriv,mul_one]
    rcases i.1.eq_or_lt with h|h
    · rw [← h,sub_zero,one_mul,add_zero]; exact d.pos _
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr i.2) (d.pos x).le) h
  simp only [AffineCell.interpolate,d.degree]
  ring

namespace Match
variable (M : Match P Z)

def relabel (t : ℝ) := interpolate (M.outgoingLabel t) (smoothTransition (t-1))
def later (t : ℝ) := M.initial.motion.curve (Z 0 0) t ∘ M.relabel t
def release (t : ℝ) := if t ≤ 1 then M.joined t else M.later t

theorem label_chart (t : ℝ) : Chart (M.relabel t) :=
  (M.out_chart t).interpolate ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem later_eq (k : t ≤ 1) : M.later t = M.outgoing t := by
  simp [later,relabel,smoothTransition.zero_of_nonpos (sub_nonpos.mpr k),
    interpolate,outgoing,Function.comp_def]

theorem before (k : t ≤ 1) : M.release t = M.joined t := if_pos k

theorem after (k : 0 ≤ t) : M.release t = M.later t := by
  by_cases p : t ≤ 1
  · rw [M.before p,M.later_eq p,joined,merge_right M.agree k]
  exact if_neg p

theorem initial_eq : M.release 0 = Z 0 := by
  rw [M.before zero_le_one,joined,merge_left le_rfl,M.in_start]

theorem final_eq (k : 2 ≤ t) :
    M.release t = M.initial.motion.curve (Z 0 0) t := by
  rw [M.after (by linarith)]
  funext x
  simp [later,relabel,interpolate,smoothTransition.one_of_one_le (show 1 ≤ t-1 by linarith)]

theorem right_smooth (k : 0 < t) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry M.relabel) (t,x) := by
  have h := M.outward.inside (M.initial.motion.advect_rows (t+1)) ⟨k,lt_add_one _⟩
    (M.initial.q x)
  have p : ContDiffAt ℝ ∞ (Function.uncurry M.outgoingLabel) (t,x) :=
    h.comp (t,x) (f:=fun z : ℝ × ℝ => (z.1,M.initial.q z.2))
      (contDiffAt_fst.prodMk (M.initial.smooth.contDiffAt.comp _ contDiffAt_snd))
  have m : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => smoothTransition (z.1-1)) (t,x) :=
    smoothTransition.contDiff.contDiffAt.comp _ (contDiffAt_fst.sub contDiffAt_const)
  exact ((contDiffAt_const.sub m).mul p).add (m.mul contDiffAt_snd)

theorem smooth (t x : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry M.release) (t,x) := by
  rcases lt_or_ge t 1 with k|k
  · apply M.regularity.1.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually (gt_mem_nhds k)] with w h
    exact congrFun (M.before (le_of_lt h)) w.2
  have v := M.initial.motion.smooth (Z 0 0) (zero_lt_one.trans_le k) (M.relabel t x)
  apply (v.comp (t,x) (f:=fun w : ℝ × ℝ => (w.1,M.relabel w.1 w.2))
    (contDiffAt_fst.prodMk (M.right_smooth (zero_lt_one.trans_le k) x))).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
    (lt_mem_nhds (zero_lt_one.trans_le k))] with w h
  exact congrFun (M.after (le_of_lt h)) w.2

end Match

end

/-! ## A global free cell from each cut of the departure branch -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

variable {η : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ}

namespace Match
variable (M : Match P Z)

theorem nonzero (t x : ℝ) : deriv (M.release t) x ≠ 0 := by
  rcases le_total t 0 with i|i
  · rw [M.before (i.trans zero_le_one),joined,merge_left i]
    exact M.in_reg i x
  rw [M.after i]
  exact (M.label_chart t).regular (M.initial.motion.nonzero _ _) x

theorem shift (t x : ℝ) :
    M.release t (x+2*π) = M.release t x + (P : ℂ) := by
  rcases le_total t 0 with i|i
  · rw [M.before (i.trans zero_le_one),joined,merge_left i,incoming,Function.comp_apply,
      Function.comp_apply,holdLeft,min_eq_left i,M.inward.shift,M.past.shift _ i]
  rw [M.after i,later,Function.comp_apply,Function.comp_apply,(M.label_chart t).degree]
  exact M.initial.motion.step_eq _ i _

theorem free (t x : ℝ) : normalDefect M.release t x = 0 := by
  rcases lt_or_ge t 1 with k|k
  · have e : HasDerivAt (fun s => M.release s x) (normalVector (M.release t) x) t := by
      rw [M.before k.le]
      apply (M.regularity.2 t x).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds k] with s h using congrFun (M.before h.le) x
    have u : ‖Flow.normal (M.release t) x‖ = 1 := by
      rw [Flow.normal,norm_mul,Flow.tangent_unit (M.nonzero t),Complex.norm_I,one_mul]
    rw [normalDefect,defect,e.deriv,normalVector,real_inner_smul_right,
      real_inner_self_eq_norm_sq,u]
    ring
  have i := zero_lt_one.trans_le k
  have d : DifferentiableAt ℝ (fun s => M.relabel s x) t :=
    ((M.right_smooth i x).comp t (f:=fun s : ℝ => (s,x))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have r : (fun s => M.release s x) =ᶠ[𝓝 t] fun s => M.later s x := by
    filter_upwards [lt_mem_nhds i] with s h using congrFun (M.after h.le) x
  rw [normalDefect,r.deriv_eq,M.after i.le]
  exact follow_normal (M.initial.motion.smooth (Z 0 0) i) (M.label_chart t)
    (M.initial.motion.nonzero _ _) (M.initial.motion.free _ i) x d

theorem image (i : t ≤ 0) : Set.range (M.release t) = Set.range (Z t) := by
  rw [M.before (i.trans zero_le_one),joined,merge_left i,incoming,holdLeft,min_eq_left i]
  exact (M.inward.diffeo t).1.2.range_comp _

theorem forward (N : Match step Z) : Comparison.Forward N.release :=
  ⟨fun t _ => N.smooth t,N.shift,fun t _ => N.nonzero t,fun t _ => N.free t⟩

end Match

/-- An entire smooth immersion for every prescribed cut. It has the exact
initial labels, traces the given ancient images and eventually agrees
pointwise with a global equal-speed solution. -/
theorem branch_forward {B : Departure.Branch} {d : ℝ} (k : B.Matches d) :
    ∃ (Y : ℝ → ℝ → ℂ) (A : Run step), Comparison.Forward Y ∧
      Y 0 = B.trajectory (B.cut d) 0 ∧ (∀ t ≥ 2, Y t = A.curve (Y 0 0) t) ∧
      ContDiff ℝ ∞ (Function.uncurry Y) ∧
      (∀ t ≤ 0, Set.range (Y t) = Set.range (B.trajectory (B.cut d) t)) ∧
      (∀ t x, deriv (Y t) x ≠ 0) ∧ ∀ t x, normalDefect Y t x = 0 := by
  obtain ⟨M⟩ := (past_cut k).matching (prescribed_start k)
  refine ⟨_,M.initial.motion,M.forward,M.initial_eq,fun t p => ?_,
    contDiff_iff_contDiffAt.mpr fun z => M.smooth z.1 z.2,
    fun _ => M.image,M.nonzero,M.free⟩
  rw [M.initial_eq]
  exact M.final_eq p

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.Chart.interpolate
#print axioms MigrationGeometry.Carrier.AffineCell.Match.initial_eq
#print axioms MigrationGeometry.Carrier.AffineCell.Match.final_eq
#print axioms MigrationGeometry.Carrier.AffineCell.Match.smooth
#print axioms MigrationGeometry.Carrier.AffineCell.Match.free
#print axioms MigrationGeometry.Carrier.AffineCell.Match.forward
#print axioms MigrationGeometry.Carrier.AffineCell.branch_forward
