import Migration.Carrier.WaveFlow.AnalyticFields

/-! # First-order corrections on any compact slow patch -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Pattern
variable (A : Pattern)

/-- Parameters are amplitude, logarithmic derivative of the scale, and
slow derivative of amplitude, in that order. -/
abbrev Args := ℝ × ℝ × ℝ

def driftTerm (U : ℝ → Waves) (t : Args) : Waves :=
  t.2.1 • U t.1 + t.2.2 • deriv U t.1

def divergenceTerm (U : ℝ → Waves) (t : Args) : Waves :=
  (2*t.2.1) • U t.1 + t.2.2 • deriv U t.1

def input (t : Args) : Input :=
  fields (px A.H t.1) (pxx A.H t.1) (A.d t.1) (vx A.H t.1)
    (driftTerm A.main t) (driftTerm (px A.H) t)
    ((2*t.2.1) • times (A.strain t.1) (px A.H t.1))
    (plusOne (A.rho t.1) (divergenceTerm A.strain t))
    (divergenceTerm A.transport t)

theorem input_zero (b : ℝ) : A.input (0,b,0) = 0 := by
  simp [input,fields,px,pxx,vx,A.zero,driftTerm,divergenceTerm,main,pulse,strain,transport,
    plusOne,rho,fraction]

theorem analytic_pull {U : ℝ → Waves} (d : Analytic U) (b : ℝ) :
    ContDiffAt ℝ ω (fun t : Args => U t.1) (0,b,0) :=
  d.comp (0,b,0) (f:=Prod.fst) contDiffAt_fst

theorem drift_diff {U : ℝ → Waves} (d : Analytic U) (b : ℝ) :
    ContDiffAt ℝ ω (driftTerm U) (0,b,0) :=
  (contDiffAt_snd.fst.smul (analytic_pull d b)).add
    (contDiffAt_snd.snd.smul (analytic_pull d.analyticAt.deriv.contDiffAt b))

theorem divergence_diff {U : ℝ → Waves} (d : Analytic U) (b : ℝ) :
    ContDiffAt ℝ ω (divergenceTerm U) (0,b,0) :=
  (((contDiffAt_const (c:=(2:ℝ))).mul contDiffAt_snd.fst).smul
    (analytic_pull d b)).add
      (contDiffAt_snd.snd.smul (analytic_pull d.analyticAt.deriv.contDiffAt b))

theorem fields_diff {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p q d w e m r s k : B → Waves} {z : B}
    (P : ContDiffAt ℝ ω p z) (Q : ContDiffAt ℝ ω q z) (D : ContDiffAt ℝ ω d z)
    (W : ContDiffAt ℝ ω w z) (E : ContDiffAt ℝ ω e z) (M : ContDiffAt ℝ ω m z)
    (R : ContDiffAt ℝ ω r z) (S : ContDiffAt ℝ ω s z) (K : ContDiffAt ℝ ω k z) :
    ContDiffAt ℝ ω (fun x => fields (p x) (q x) (d x) (w x) (e x) (m x)
      (r x) (s x) (k x)) z := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact P
  · exact Q
  · exact D
  · exact W
  · exact E
  · exact M
  · exact R
  · exact S
  · exact K

theorem input_diff (b : ℝ) : ContDiffAt ℝ ω A.input (0,b,0) := by
  have p := analytic_pull (px_smooth A.smooth) b
  have rb := analytic_pull A.strain_analytic b
  have t := divergence_diff A.strain_analytic b
  have r := analytic_pull A.rho_analytic b
  exact fields_diff p (analytic_pull A.bend_analytic b) (analytic_pull A.dsmooth b)
    (analytic_pull A.grad_analytic b) (drift_diff A.main_analytic b)
    (drift_diff (px_smooth A.smooth) b)
    (((contDiffAt_const (c:=(2:ℝ))).mul contDiffAt_snd.fst).smul (eval_times rb p))
    (t.add (eval_times r t)) (divergence_diff A.transport_analytic b)

end Pattern
end Slow

end

/-! ## Analytic first variation along the full line of zero amplitudes -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Pattern
variable (A : Pattern)

def Regular (a : ℝ) : Prop := A.Valid a ∧
  ContDiffAt ℝ ω A.main a ∧ ContDiffAt ℝ ω (px A.H) a ∧ ContDiffAt ℝ ω (pxx A.H) a ∧
  ContDiffAt ℝ ω A.rho a ∧ ContDiffAt ℝ ω (vx A.H) a ∧ ContDiffAt ℝ ω A.d a ∧
  ContDiffAt ℝ ω A.strain a ∧ ContDiffAt ℝ ω A.transport a

theorem regular_near : ∀ᶠ a in 𝓝 (0:ℝ), A.Regular a := by
  have z : (ω : ℕ∞ω) ≠ ∞ := by simp
  filter_upwards [A.near,A.main_analytic.eventually z,(px_smooth A.smooth).eventually z,
    A.bend_analytic.eventually z,A.rho_analytic.eventually z,A.grad_analytic.eventually z,
    A.dsmooth.eventually z,A.strain_analytic.eventually z,A.transport_analytic.eventually z]
    with a k m p q v w d s j
  exact ⟨k,m,p,q,v,w,d,s,j⟩

structure Good (t : Args) (U : Args → Correction) : Prop where
  profile : A.Regular t.1
  data : ContDiffAt ℝ ω A.input t
  analytic : ContDiffAt ℝ ω U t
  solves : Solves (A.input t) (U t)

theorem analytic_family :
    ∃ U : Args → Correction, (∀ b, U (0,b,0) = 0) ∧
      ∀ b : ℝ, ∀ᶠ t in 𝓝 ((0,b,0) : Args), A.Good t U := by
  obtain ⟨u,C,h,e,g⟩ := solve_change
  refine ⟨u ∘ A.input,fun b => by rw [Function.comp_apply,input_zero,e],fun b => ?_⟩
  have d := A.input_diff b
  have l : Tendsto A.input (𝓝 ((0,b,0) : Args)) (𝓝 0) := by
    rw [← A.input_zero b]
    exact d.continuousAt
  filter_upwards [(continuousAt_fst (p:=((0,b,0) : Args))).eventually A.regular_near,
    d.eventually (by simp),l.eventually g] with t p f q
  exact ⟨p,f,q.1.comp t f,q.2.1⟩

end Pattern

/-- A single parameter window suffices over a compact set of slow positions. -/
theorem uniform_window {E : Type} [TopologicalSpace E] {s : Set E}
    (k : IsCompact s) {P : ℝ × E → Prop}
    (b : ∀ x ∈ s, ∀ᶠ y in 𝓝 ((0:ℝ),x), P y) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a : ℝ, |a|≤δ → ∀ x ∈ s, P (a,x) := by
  have h : ({0} : Set ℝ) ×ˢ s ⊆ interior {z | P z} := by
    rintro ⟨y,x⟩ ⟨rfl,hx⟩
    exact mem_interior_iff_mem_nhds.mpr (b x hx)
  obtain ⟨u,v,p,_,m,n,l⟩ :=
    generalized_tube_lemma isCompact_singleton k isOpen_interior h
  obtain ⟨d,hd,w⟩ := Metric.mem_nhds_iff.mp (p.mem_nhds (m (mem_singleton _)))
  refine ⟨d/2,by positivity,fun a ha x hx => interior_subset (l ⟨w ?_,n hx⟩)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  linarith

end Slow

end

/-! ## Localization along an arbitrary smooth slow modulation -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
open Pattern

def schedule (D β : ℝ → ℝ) (z : ℝ × ℝ) : Args :=
  (z.1*D z.2,β z.2,z.1*deriv D z.2)

theorem schedule_smooth {D β : ℝ → ℝ} (d : ContDiff ℝ ∞ D) (b : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (schedule D β) :=
  (contDiff_fst.mul (d.comp contDiff_snd)).prodMk
    ((b.comp contDiff_snd).prodMk (contDiff_fst.mul
      ((contDiff_infty_iff_deriv.mp d |>.2).comp contDiff_snd)))

theorem schedule_zero (D β : ℝ → ℝ) (x : ℝ) :
    schedule D β (0,x) = (0,β x,0) := by simp [schedule]

structure Run (A : Pattern) (D β : ℝ → ℝ) (U : Args → Correction)
    (K : Set ℝ) (δ : ℝ) : Prop where
  d : ContDiff ℝ ∞ D
  b : ContDiff ℝ ∞ β
  compact : IsCompact K
  pos : 0 < δ
  zero : ∀ b, U (0,b,0) = 0
  good : ∀ l : ℝ, |l|≤δ → ∀ x ∈ K, A.Good (schedule D β (l,x)) U

theorem execute (A : Pattern) {D β : ℝ → ℝ} (d : ContDiff ℝ ∞ D)
    (b : ContDiff ℝ ∞ β) {K : Set ℝ} (k : IsCompact K) :
    ∃ U δ, Run A D β U K δ := by
  obtain ⟨U,p,h⟩ := A.analytic_family
  have s : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),x), A.Good (schedule D β z) U := by
    intro x _
    apply (schedule_smooth d b).continuous.continuousAt.eventually (p:=fun z => A.Good z U)
    rw [schedule_zero]
    exact h (β x)
  obtain ⟨δ,i,a⟩ := uniform_window k (P:=fun z => A.Good (schedule D β z) U) s
  exact ⟨U,δ,d,b,k,i,p,a⟩

def change (U : Args → Correction) (D β : ℝ → ℝ) (z : ℝ × ℝ) := U (schedule D β z)
def packet (A : Pattern) (D β : ℝ → ℝ) (z : ℝ × ℝ) := A.input (schedule D β z)

namespace Run

variable {A : Pattern} {D β : ℝ → ℝ} {U : Args → Correction} {K : Set ℝ}
  {δ l : ℝ} (h : Run A D β U K δ)

include h

theorem smooth (hl : |l|≤δ) (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (change U D β) (l,x) ∧ ContDiffAt ℝ ∞ (packet A D β) (l,x) := by
  have d := (schedule_smooth h.d h.b).contDiffAt (x:=(l,x))
  have q := h.good l hl x hx
  exact ⟨(q.analytic.of_le (by simp)).comp _ d,(q.data.of_le (by simp)).comp _ d⟩

theorem solves (hl : |l|≤δ) (hx : x ∈ K) :
    Solves (packet A D β (l,x)) (change U D β (l,x)) :=
  (h.good l hl x hx).solves

theorem at_zero (x : ℝ) :
    change U D β (0,x) = 0 ∧ packet A D β (0,x) = 0 := by
  rw [change,packet,schedule_zero,A.input_zero,h.zero]
  exact ⟨rfl,rfl⟩

theorem off (l : ℝ) (k : D x=0) (i : deriv D x=0) :
    change U D β (l,x) = 0 ∧ packet A D β (l,x) = 0 := by
  simp only [change,packet,schedule,k,i,mul_zero,h.zero,A.input_zero,and_self]

end Run
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.input_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.input_diff
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.analytic_family
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.uniform_window
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.execute
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Run.smooth
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Run.solves
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Run.off
