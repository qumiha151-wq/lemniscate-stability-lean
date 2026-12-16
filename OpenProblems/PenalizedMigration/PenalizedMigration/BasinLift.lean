import PenalizedMigration.ChargeTransfer

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {θ : ℝ → ℝ → ℝ} {γ : ℝ → ℂ} {r c lam : ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

theorem lift (p : Deformation h θ A M) (hh : 0<h) (hr : 0<r)
    (pg : Function.Periodic γ period)
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x)
    (a : ℝ) (high : ∀ x, 0 < (γ x).im)
    (low : ∀ x, (plane (γ 0) r (A a) (M a) h x).im < 0)
    (hc : 0<c) (penalty : M a 0 / (c*r)^2 = lam) :
    Reaches γ c lam := by
  let Y := plane ((c:ℂ)*γ 0) (c*r) (A a) (M a)
  have start (x : ℝ) : Y 0 x = (c:ℂ)*γ x := by
    unfold Y
    rw [dilate,same_start p r a v]
  have pc : Function.Periodic (Y 0) period := by
    intro x
    rw [start,start,pg x]
  obtain ⟨T,X,l,d,s,f,_⟩ := physical_lift p hh ((c:ℂ)*γ 0) (mul_pos hc hr) a pc
  rw [penalty] at d
  refine ⟨T,X,d,fun x => (congrFun s x).trans (start x),?_,?_⟩
  · intro x
    rw [(congrFun s x).trans (start x),Complex.im_ofReal_mul]
    exact mul_pos hc (high x)
  · apply earlier d.pos d.cont (fun t ht => (d.slices t ht).1)
    intro x
    rw [f,Function.comp_apply,dilate,Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg hc (low (l x))

theorem every_label {Y : ℝ → ℂ} (p : Function.Periodic Y period) {P : ℂ → Prop}
    (test : ∀ x ∈ Icc 0 period, P (Y x)) : ∀ x, P (Y x) := by
  intro x
  obtain ⟨u,hu,e⟩ := p.exists_mem_Ico₀ period_pos x
  rw [e]
  exact test u (Ico_subset_Icc_self hu)

theorem from_signs (p : Deformation h θ A M) (hh : 0<h) (hr : 0<r)
    (pg : Function.Periodic γ period)
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x)
    (a : ℝ) (test : ∀ x ∈ Icc (0:ℝ) period,
      0 < (plane (γ 0) r (A a) (M a) 0 x).im ∧ (plane (γ 0) r (A a) (M a) h x).im < 0)
    (hc : 0<c) (penalty : M a 0 = lam*(c*r)^2) : Reaches γ c lam := by
  have ini := same_start p r a v
  have closed : Function.Periodic (plane (γ 0) r (A a) (M a) 0) period := ini.symm ▸ pg
  rw [ini] at test
  have high := every_label pg (P:=fun y => 0 < y.im) (fun x hx => (test x hx).1)
  have low := every_label (plane_periodic p (γ 0) r a closed (right_mem_Icc.mpr hh.le))
    (P:=fun y => y.im < 0) (fun x hx => (test x hx).2)
  apply lift p hh hr pg v a high low hc
  rw [penalty,mul_div_cancel_right₀ _ (sq_pos_of_pos (mul_pos hc hr)).ne']

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.lift
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.from_signs
