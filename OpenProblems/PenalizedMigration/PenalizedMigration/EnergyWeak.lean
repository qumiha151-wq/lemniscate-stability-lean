import PenalizedMigration.EnergyTime

/-! The fourth derivative provides all the dissipation needed for the angle. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

namespace Path

/-- Spatial jets and the equations at one native time. -/
structure Law (X : Path) (t : ℝ) where
  vx : ℝ → ℝ
  vxx : ℝ → ℝ
  qtx : ℝ → ℝ
  fourth : Continuous vxx
  dv : ∀ x, HasDerivAt (X.atTime t).v (vx x) x
  dvx : ∀ x, HasDerivAt vx (vxx x) x
  dqt : ∀ x, HasDerivAt (X.qt t) (qtx x) x
  dqtx : ∀ x, HasDerivAt qtx (X.vt t x) x
  per_v : (X.atTime t).v 1 = (X.atTime t).v 0
  per_vx : vx 1 = vx 0
  per_qt : X.qt t 1 = X.qt t 0
  per_qtx : qtx 1 = qtx 0
  angle : ∀ x, X.qt t x = (X.atTime t).N x - vxx x
  length : X.lt t = (X.atTime t).rate
  height : X.ct t = (X.atTime t).drift

variable {X Y : Path} {t : ℝ}

theorem Law.mean (p : X.Law t) : av (X.qt t) = av (X.atTime t).N := by
  rw [show X.qt t = fun x => (X.atTime t).N x - p.vxx x from funext p.angle,
    av_sub (X.atTime t).cN p.fourth]
  have hz : av p.vxx = 0 := by
    rw [av, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.dvx x)
      (p.fourth.intervalIntegrable ..),p.per_vx,sub_self]
  rw [hz,sub_zero]

theorem double_parts {f g u v a b : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (u x) x)
    (hg : ∀ x, HasDerivAt g (v x) x) (hu : ∀ x, HasDerivAt u (a x) x)
    (hv : ∀ x, HasDerivAt v (b x) x) (ha : Continuous a) (hb : Continuous b)
    (pf : f 1 = f 0) (pg : g 1 = g 0) (pu : u 1 = u 0) (pv : v 1 = v 0) :
    av (fun x => f x * b x) = av (fun x => a x * g x) := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun x => (hv x).continuousAt)
  unfold av
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hf x)
    (fun x _ => hv x) (cu.intervalIntegrable ..) (hb.intervalIntegrable ..),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hu x)
    (fun x _ => hg x) (ha.intervalIntegrable ..) (cv.intervalIntegrable ..),pf,pg,pu,pv]
  ring

theorem cross_bound (p : X.Law t) (q : Y.Law t) :
    2 * av (X.cross Y t) ≤ mass (fun x => (X.atTime t).N x - (Y.atTime t).N x) := by
  let f := fun x => p.vxx x - q.vxx x
  let g := fun x => (X.atTime t).N x - (Y.atTime t).N x
  have hf : Continuous f := p.fourth.sub q.fourth
  have hg : Continuous g := (X.atTime t).cN.sub (Y.atTime t).cN
  have hx : av (X.cross Y t) = av (fun x => f x * (g x - f x)) := by
    have hi : av (X.cross Y t) = av (fun x => f x * (X.qt t x - Y.qt t x)) := by
      apply double_parts
        (f := fun x => (X.atTime t).v x - (Y.atTime t).v x)
        (g := fun x => X.qt t x - Y.qt t x) (u := fun x => p.vx x - q.vx x)
        (v := fun x => p.qtx x - q.qtx x) (a := f) (b := fun x => X.vt t x - Y.vt t x)
        (fun x => (p.dv x).sub (q.dv x)) (fun x => (p.dqt x).sub (q.dqt x))
        (fun x => (p.dvx x).sub (q.dvx x)) (fun x => (p.dqtx x).sub (q.dqtx x))
        hf ((X.cvt.comp (continuous_const.prodMk continuous_id)).sub
          (Y.cvt.comp (continuous_const.prodMk continuous_id)))
      · rw [p.per_v,q.per_v]
      · rw [p.per_qt,q.per_qt]
      · rw [p.per_vx,q.per_vx]
      · rw [p.per_qtx,q.per_qtx]
    rw [hi]
    congr 1
    funext x
    rw [p.angle,q.angle]
    unfold f g
    ring
  rw [hx, ← av_scale]
  apply av_mono (f := fun x => 2*(f x*(g x-f x))) (g := fun x => g x^2)
    (continuous_const.mul (hf.mul (hg.sub hf))) (hg.pow 2)
  intro x _
  nlinarith [sq_nonneg (g x - f x)]

end Path

end PenalizedMigration.AngleEnergy
