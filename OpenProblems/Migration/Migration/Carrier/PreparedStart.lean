import Migration.Carrier.NormalizedFit

/-! # An embedded reference and the two first-order errors control the normalized starts -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {D : ℕ → ℝ → ℂ} {η : ℕ → ℝ} {C : ℝ}

/-- A single reference curve is enough at the start. -/
theorem reference (h : Embedded U) :
    Chord.Family (fun _ : Unit => U) (fun _ : Unit => deriv U) π := by
  apply Chord.closed_family
  · exact h.reg.continuous.comp continuous_snd
  · exact (h.reg.continuous_deriv le_rfl).comp continuous_snd
  · exact fun _ s => (h.reg.differentiable (by decide) s).hasDerivAt
  · exact fun _ => h.regular
  · exact fun _ => h.per
  · exact fun _ => by simpa only [zero_add] using h.simple 0

structure Start (U : ℝ → ℂ) (D : ℕ → ℝ → ℂ) (C : ℝ) (η : ℕ → ℝ) : Prop where
  ref : Embedded U
  err : Tendsto η atTop (𝓝 0)
  reg : ∀ᶠ n in atTop, ContDiff ℝ 1 (D n)
  fit : ∀ᶠ n in atTop, Chord.Fit U (deriv U) (D n) n C (η n)

theorem Start.embedded (h : Start U D C η) :
    ∀ᶠ n in atTop, Embedded (Repeat.normalize n (D n)) := by
  obtain ⟨n,f⟩ := h.fit.exists
  have q := (norm_nonneg _).trans (f.position 0)
  obtain ⟨e,R,m,p,_,j,k⟩ := (reference h.ref).embedding q
  filter_upwards [h.reg,h.fit,h.err.eventually_lt_const p,
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R))] with n d g l t
  exact fit_embedded g d j (k _ t () _ ⟨g.pos,g.per,g.diff,g.position,
    fun s => (g.slope s).trans l.le⟩).1

theorem Start.length (h : Start U D C η) :
    Tendsto (fun n => Repeat.length (Repeat.normalize n (D n))) atTop
      (𝓝 (Repeat.length U / drift)) := by
  apply length_first (h.ref.reg.continuous_deriv le_rfl) h.reg h.err
  filter_upwards [h.fit] with n f s _
  simpa only [mul_div_cancel_left₀ _ f.pos.ne'] using f.slope (n*s)

theorem Start.near (h : Start U D C η) (p : 0 < r) :
    ∀ᶠ n in atTop, Near (Repeat.normalize n (D n)) U r := by
  have t : Tendsto (fun n : ℕ => C/((n:ℝ)*drift)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const drift_pos)
  filter_upwards [h.fit,t.eventually_lt_const p] with n f j x hx
  obtain ⟨y,a,l⟩ := fit_near f x hx
  exact ⟨y,a,l.trans j.le⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Start.embedded
#print axioms MigrationGeometry.Carrier.Gap.Start.length
#print axioms MigrationGeometry.Carrier.Gap.Start.near
