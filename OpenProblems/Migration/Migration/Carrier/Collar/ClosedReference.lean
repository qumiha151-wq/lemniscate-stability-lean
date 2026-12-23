import Migration.Carrier.Collar.FullVelocity
import Migration.Carrier.Flattening.AutomaticExit

/-! # One reference motion for all time intervals and arbitrary integer winding -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Collar

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery Ordinary
variable {h a b t S x : ℝ} {j : ℕ} {θ u : ℝ → ℝ → ℝ} {γ : ℝ → ℂ}
  {X Y : ℝ → ℝ → ℂ}
open Modulation Macroscopic

/-- The extension is smooth on both sides of zero. Immersion and the
geometric evolution law are asserted only at nonnegative times. -/
structure Forward (γ : ℝ → ℂ) (X : ℝ → ℝ → ℂ) : Prop where
  start : X 0 = γ
  cycle : Cyclic X
  smooth : ContDiff ℝ ∞ (Function.uncurry X)
  immersed : ∀ t, 0 ≤ t → ∀ x, deriv (X t) x ≠ 0
  free : ∀ t, 0 ≤ t → ∀ x, normalDefect X t x = 0

theorem Forward.benchmark (p : Forward γ X) (S : ℝ) : Benchmark S X :=
  ⟨p.cycle,⟨1,zero_lt_one,fun _ _ _ => p.smooth.contDiffAt,fun t i => p.immersed t i.1⟩,
    fun t i => p.free t i.1⟩

theorem forward_of_journey (A : Journey γ) (hp : 0 < A.H) :
    ∃ X, Forward γ X ∧ ∀ t ∈ Icc 0 A.H, X t = A.curve t := by
  obtain ⟨Y,V,e,old,interior⟩ := A.entire hp
  obtain ⟨F,per,eq,d,v⟩ := extension A hp
  let X := fun t => if 0 ≤ t then Y t else F t
  have right (t) (i : 0 ≤ t) : X t = Y t := if_pos i
  have near (t) (i : t < A.H) : X t = F t := by
    by_cases j : 0 ≤ t
    · rw [right t j,(old t ⟨j,i.le⟩).1,eq t ⟨j,i⟩]
    · exact if_neg j
  have same (t) (i : t ∈ Icc 0 A.H) : X t = A.curve t :=
    (right t i.1).trans (old t i).1
  have reg (t) (i : 0 ≤ t) := (e (t+1) (by linarith)).2.2.2.1 t ⟨i,lt_add_one t |>.le⟩
  refine ⟨X,⟨(same 0 ⟨le_rfl,hp.le⟩).trans A.start,?_,?_,?_,?_⟩,same⟩
  · intro t
    rcases le_or_gt 0 t with i|i
    · rw [right _ i]; exact (reg t i).1
    · rw [near _ (i.trans hp)]; exact per t
  · apply contDiff_iff_contDiffAt.mpr
    rintro ⟨t,x⟩
    rcases lt_or_ge t A.H with i|i
    · apply (d t i x).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds i)] with z hz
      exact congrFun (near z.1 hz) z.2
    · have j := hp.trans_le i
      apply (interior t j x).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds j)] with z hz
      exact congrFun (right z.1 (le_of_lt hz)) z.2
  · intro t i
    rw [right _ i]; exact (reg t i).2.2
  · intro t i x
    rcases i.eq_or_lt with j|j
    · subst t
      have r : HasDerivAt (fun u => X u x) (A.rate 0 x) 0 := by
        apply (v 0 ⟨le_rfl,hp⟩ x).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hp] with u hu
        exact congrFun (near u hu) x
      rw [normalDefect,r.deriv,same 0 ⟨le_rfl,hp.le⟩,prescribed]
      exact project (A.nonzero 0) x _
    · have k := (e (t+1) (by linarith)).2.2.2.2 t ⟨j,lt_add_one _⟩ x
      have r : (fun u => X u x) =ᶠ[𝓝 t] fun u => Y u x := by
        filter_upwards [lt_mem_nhds j] with u hu
        exact congrFun (right u (le_of_lt hu)) x
      rw [normalDefect,(k.congr_of_eventuallyEq r).deriv,right _ i]
      exact project (reg t i).2.2 x _

end

/-! ## A complete reference motion from every smooth periodic immersion -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery Ordinary
variable {h a b t S x : ℝ} {j : ℕ} {θ u : ℝ → ℝ → ℝ} {γ : ℝ → ℂ}
  {X Y : ℝ → ℝ → ℂ}
open Modulation Macroscopic Comparison NormalFlow

theorem Forward.original {L : ℝ → ℝ} (v : Forward (γ ∘ L) X)
    (onto : Function.Surjective L) (sm : ContDiff ℝ ∞ L) (pos : ∀ s, 0 < deriv L s)
    (shift : ∀ s, L (s+period) = L s+period) :
    ∃ Y, Forward γ Y ∧ ∀ t, Y t ∘ L = X t := by
  let E := ((strictMono_of_deriv_pos pos).orderIsoOfSurjective L onto).toHomeomorph
  let q : ℝ → ℝ := E.symm
  have dq : ContDiff ℝ ∞ q := E.contDiff_symm_deriv (fun s => (pos s).ne')
    (fun s => (sm.differentiable (by simp) s).hasDerivAt) sm
  have inv (u : ℝ) : L (q u)=u := E.apply_symm_apply u
  have qp (u : ℝ) : 0<deriv q u := by
    have der := ((sm.differentiable (by simp) _).hasDerivAt.comp u
      (dq.differentiable (by simp) u).hasDerivAt).deriv
    have idEq : L ∘ q=id := funext inv
    rw [idEq,deriv_id] at der
    by_contra! n
    have np := mul_nonpos_of_nonneg_of_nonpos (pos (q u)).le n
    linarith
  have degree (u : ℝ) : q (u+PhysicalModes.period)=q u+PhysicalModes.period := by
    apply (strictMono_of_deriv_pos pos).injective
    rw [inv,shift,inv]
  refine ⟨fun t => X t ∘ q,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · funext u
    simp only [v.start,Function.comp_apply,inv]
  · intro t x
    change X t (q (x+period)) = X t (q x)
    rw [degree]
    exact v.cycle t _
  · exact v.smooth.comp (f:=fun z : ℝ × ℝ => (z.1,q z.2))
      (contDiff_fst.prodMk (dq.comp contDiff_snd))
  · intro t it x
    have sx : ContDiff ℝ ∞ (X t) := smooth_slice (fun _ => v.smooth.contDiffAt)
    have d := ((sx.differentiable (by simp) _).hasDerivAt.scomp x
      (dq.differentiable (by simp) x).hasDerivAt).deriv
    rw [d]
    exact smul_ne_zero (qp x).ne' (v.immersed t it (q x))
  · intro t it x
    have sx : ContDiff ℝ ∞ (X t) := smooth_slice (fun _ => v.smooth.contDiffAt)
    obtain ⟨_,N,F⟩ := finite_relabel_force (sx.of_le (by decide)) (v.immersed t it)
      (dq.differentiable (by simp)) qp
    rw [normalDefect,defect,N,F]
    exact v.free t it (q x)
  · intro t
    funext x
    exact congrArg (X t) ((strictMono_of_deriv_pos pos).injective (inv (L x)))

/-- A fixed trajectory, smooth at the initial slice, with no winding restriction. -/
theorem closed_forward (p : Phase γ) : ∃ X, Forward γ X := by
  obtain ⟨L,b,c,j,s,n,r,f,v⟩ := prepare PhysicalModes.period_pos p.cyclic p.regular p.nonzero
  obtain ⟨A,a⟩ := v.travel zero_lt_one
  obtain ⟨X,y,_⟩ := forward_of_journey A (zero_lt_one.trans a)
  obtain ⟨Z,w,_⟩ := y.original b c j s
  exact ⟨Z,w⟩

theorem all_intervals (p : Phase γ) :
    ∃ X, X 0 = γ ∧ ∀ S, 0 < S → Benchmark S X := by
  obtain ⟨X,q⟩ := closed_forward p
  exact ⟨X,q.start,fun S _ => q.benchmark S⟩

variable {ν ζ : ℂ}

theorem terminal_phase (w : Shrinking Y ζ) : Phase (Y 0) := by
  obtain ⟨l,ne,h,_⟩ := w.approach
  obtain ⟨α,A,ε,r,c,p,_,_,i⟩ := h.exists
  have k : (0:ℝ) ∈ Icc (A-ε) (0+ε) := ⟨by linarith [i.1,i.2],by linarith⟩
  exact ⟨smooth_slice (c.smooth 0 k),p 0,c.regular 0 k⟩

/-- Once a shrinking simple phase is given the ordinary reference exists.
Only its strict height gain is a further geometric condition. -/
theorem reference (w : Shrinking Y ζ) :
    ∃ X, Forward (Y 0) X ∧
      ∀ S : ℝ, 0 < S → ∀ ν, ‖ν‖ = 1 → Gap.height ν ζ < Gap.bottom ν (X S) →
        Switch ν ζ Y X S := by
  obtain ⟨X,p⟩ := closed_forward (terminal_phase w)
  exact ⟨X,p,fun S s _ v g =>
    Flattening.switch_of_curves w (p.benchmark S) s p.start v g⟩

end

end Collar

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Collar.forward_of_journey
#print axioms MigrationGeometry.Carrier.Collar.Forward.benchmark
#print axioms MigrationGeometry.Carrier.Collar.closed_forward
#print axioms MigrationGeometry.Carrier.Collar.all_intervals
#print axioms MigrationGeometry.Carrier.Collar.reference
