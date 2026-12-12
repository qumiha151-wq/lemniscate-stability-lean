import PenalizedMigration.EnergyGauge

/-! Uniform-label kinematics imply the comparison hypotheses. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

namespace Path

structure Kinematics (X : Path) (t : ℝ) where
  base : (X.atTime t).Gauge
  w' : ℝ → ℝ
  cw' : Continuous w'
  dw : ∀ x, HasDerivAt base.w (w' x) x
  pw : base.w 1 = base.w 0
  qtx : ℝ → ℝ
  dqt : ∀ x, HasDerivAt (X.qt t) (qtx x) x
  dqtx : ∀ x, HasDerivAt qtx (X.vt t x) x
  per_qt : X.qt t 1 = X.qt t 0
  per_qtx : qtx 1 = qtx 0
  velocity : ∀ x, ∃ fx, HasDerivAt ((X.atTime t).F base.w) fx x ∧
    X.qt t x = fx + (X.atTime t).u x * base.a x
  length : X.lt t = (X.atTime t).L * base.b
  centre : X.ct t = av base.vertical

def Evolves (X : Path) (T : ℝ) := ∀ t ∈ Ico (0:ℝ) T, Nonempty (X.Kinematics t)

variable {X Y : Path} {t T R : ℝ}

def Kinematics.law (h : X.Kinematics t) : X.Law t where
  vx := h.base.w
  vxx := h.w'
  qtx := h.qtx
  fourth := h.cw'
  dv := h.base.dv
  dvx := h.dw
  dqt := h.dqt
  dqtx := h.dqtx
  per_v := h.base.pv
  per_vx := h.pw
  per_qt := h.per_qt
  per_qtx := h.per_qtx
  angle := by
    intro x
    obtain ⟨fx,hfx,heq⟩ := h.velocity x
    exact heq.trans (h.base.angle_velocity (h.dw x) hfx)
  length := by rw [h.length,h.base.log_rate,Slice.rate,mul_neg]
  height := h.centre.trans h.base.centroid_velocity

/-- The winding is constant by periodicity of the angular velocity. -/
theorem Evolves.jump (h : X.Evolves T) (ht : t ∈ Icc (0:ℝ) T) :
    (X.atTime t).q 1 - (X.atTime t).q 0 = (X.atTime 0).q 1 - (X.atTime 0).q 0 := by
  let f := fun s => (X.atTime s).q 1 - (X.atTime s).q 0
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s =>
    ((X.dq s 1).sub (X.dq s 0)).continuousAt
  have hd : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt f 0 s := by
    intro s hs
    obtain ⟨p⟩ := h s ⟨hs.1.le,hs.2.trans_le ht.2⟩
    apply ((X.dq s 1).sub (X.dq s 0)).congr_deriv
    rw [p.per_qt,sub_self]
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := t)
    (f := f) (f' := fun _ => (0:ℝ)) ht.1 hf.continuousOn hd (continuous_const.intervalIntegrable ..)
  apply sub_eq_zero.mp
  change f t - f 0 = 0
  rw [← eq]
  simp

structure Launch (X Y : Path) : Prop where
  phase : (X.atTime 0).q = (Y.atTime 0).q
  len : (X.atTime 0).L = (Y.atTime 0).L
  center : (X.atTime 0).c = (Y.atTime 0).c

theorem Launch.cost (h : Launch X Y) (hf : (Y.atTime 0).μ = 0) :
    X.err Y 0 = (X.atTime 0).μ ^ 2 := by
  have hu : (X.atTime 0).u = (Y.atTime 0).u := by
    funext x
    have hi := (X.atTime 0).dq x
    rw [h.phase] at hi
    exact hi.unique ((Y.atTime 0).dq x)
  have hv : (X.atTime 0).v = (Y.atTime 0).v := by
    funext x
    have hi := (X.atTime 0).du x
    rw [hu] at hi
    exact hi.unique ((Y.atTime 0).du x)
  simp [err,energy,hf,h.len,h.center,h.phase,hv,mass,av]

theorem Launch.comparison (h : Launch X Y) (hx : X.Evolves T) (hy : Y.Evolves T)
    (hR : ∀ s ∈ Icc (0:ℝ) T, Reference R (Y.atTime s)) : Comparison X Y R T := by
  refine ⟨hR,?_,fun s hs => (hx s hs).map Kinematics.law,fun s hs => (hy s hs).map Kinematics.law⟩
  intro s hs
  have hx' := hx.jump hs
  rw [h.phase] at hx'
  unfold Matched
  linarith only [hx',hy.jump hs]

end Path

theorem Slice.recover {X : Slice} {y : ℝ → ℝ}
    (dy : ∀ x, HasDerivAt y (X.L * sin (X.q x)) x) (hc : av y = X.c) (x : ℝ) :
    y x = X.height x := by
  have hy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (dy t).continuousAt)
  have hp : prim (fun u => X.L * sin (X.q u)) = fun u => y u - y 0 := by
    funext u
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dy t)
      ((continuous_const.mul (continuous_sin.comp X.cq)).intervalIntegrable ..)
  rw [Slice.height,hp,av_sub hy continuous_const,av_const,hc]
  ring

end PenalizedMigration.AngleEnergy
