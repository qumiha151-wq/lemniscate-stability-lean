import Migration.Stress.Flow
import Migration.Stress.Radius

/-! Energy dissipation and the chain rule for observation windows. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

namespace Motion
variable (m : Motion)
def flux (t s : ℝ) := m.Ks t s*m.F t s - m.K t s*m.Fs t s + m.v t s*m.K t s^2/2
def dFlux (t s : ℝ) :=
  (m.p t).ddk s*m.F t s - m.K t s*m.Fss t s +
    m.vs t s*m.K t s^2/2 + m.v t s*m.K t s*m.Ks t s
def energy (t : ℝ) := (m.p t).energy (m.L t)
def diss (t : ℝ) := (m.p t).diss (m.L t)

end Motion

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

theorem flux_s {t : ℝ} (ht : t ∈ Icc 0 S) (s : ℝ) :
    HasDerivAt (m.flux t) (m.dFlux t s) s := by
  apply (((((m.p t).d1 s).mul (h.df t ht s)).sub
    (((m.p t).d0 s).mul (h.df' t ht s))).add
    (((h.dv t ht s).mul (((m.p t).d0 s).pow 2)).div_const 2)).congr_deriv
  norm_num [Motion.dFlux,Motion.K,Motion.Ks]
  ring

theorem periodic_flux {t : ℝ} (ht : t ∈ Icc 0 S) : Function.Periodic (m.flux t) (m.L t) := by
  have c := h.loop ht
  have d : Function.Periodic (m.Fs t) (m.L t) := periodic_derivative c.F (h.df t ht)
  intro s
  simp only [Motion.flux,Motion.K,Motion.F,Motion.Ks,c.dk s,c.F s,c.period s,d s,h.pv t ht s]

theorem vs_eq {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    m.vs t s = m.Lt t / m.L t - m.F t s*m.K t s := by
  rw [eq_sub_iff_add_eq]
  exact (eq_div_iff (h.pos t (Ioo_subset_Icc_self ht)).ne').mpr
    (by linarith only [(h.first_law ht s).1])

theorem cv_s {t : ℝ} (ht : t ∈ Ioo 0 S) : Continuous (m.vs t) := by
  rw [show m.vs t = fun s => m.Lt t / m.L t - m.F t s*m.K t s by exact funext (h.vs_eq ht)]
  exact continuous_const.sub ((m.p t).cF.mul (m.p t).ck)

theorem cFlux {t : ℝ} (ht : t ∈ Ioo 0 S) : Continuous (m.dFlux t) := by
  let p := m.p t
  have cv : Continuous (m.v t) := h.cv.comp (continuous_const.prodMk continuous_id)
  exact ((((p.c2.mul p.cF).sub (p.ck.mul (h.cFss t (Ioo_subset_Icc_self ht)))).add
    (((h.cv_s ht).mul (p.ck.pow 2)).div_const 2))).add ((cv.mul p.ck).mul p.cdk)

theorem conservation {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    m.Lt t*(m.K t s^2/2)+m.L t*(m.K t s*m.kt t s) =
      m.L t*(-m.F t s^2+m.dFlux t s) := by
  have f : (m.p t).ddk s = m.F t s-m.K t s^3/2 := by
    unfold Motion.F Motion.K Jet.F
    ring
  rw [Motion.dFlux,h.curvature_t ht,← (h.first_law ht s).1,f]
  ring

theorem cE : Continuous m.energy := (c_period h.cL (f:=fun u s => m.K u s^2) (h.ck.pow 2)).div_const _
theorem cD : Continuous m.diss := c_period h.cL (f:=fun u s => m.F u s^2) (h.cF.pow 2)

theorem energy_law {t : ℝ} (ht : t ∈ Ioo 0 S) :
    HasDerivAt m.energy (-m.diss t) t := by
  let f := fun u s => m.K u s^2/2
  let ft := fun u s => m.K u s*m.kt u s
  have df (u : ℝ) (hu : u ∈ Ioo 0 S) (q : ℝ) :
      HasDerivAt (fun r => mat m.L f r q) (mat m.L ft u q) u := by
    apply (((h.dK u hu q).pow 2).div_const 2).congr_deriv
    norm_num [mat,ft]
    ring
  have e : m.energy = fun u => ∫ s in (0:ℝ)..m.L u, f u s := by
    funext u
    unfold f Motion.energy Jet.energy Motion.K
    rw [intervalIntegral.integral_div]
  have p := h.periodic_flux (Ioo_subset_Icc_self ht) 0
  rw [zero_add] at p
  have w := period_deriv (f:=f) (ft:=ft) ht h.cL h.cLt ((h.ck.pow 2).div_const 2) (h.ck.mul h.ckt)
    h.dl df (g:=fun s => -m.F t s^2) (((m.p t).cF.pow 2).neg) (h.cFlux ht)
    (h.flux_s (Ioo_subset_Icc_self ht)) p (h.conservation ht)
  rw [intervalIntegral.integral_neg] at w
  rw [e]
  exact w

end Flow

end

section

open Real MeasureTheory
open scoped Interval

/-- A C¹ cut. At the junction the difference quotient is the positive part. -/
theorem positive_square (x : ℝ) :
    HasDerivAt (fun z : ℝ => (max z 0)^2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with l|e|r
  · rw [max_eq_right l.le,mul_zero]
    apply (hasDerivAt_const x ((0:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y hy
    exact congrArg (· ^ 2) (max_eq_right (show y ≤ 0 from le_of_lt hy))
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have e : (fun t : ℝ => t⁻¹ • ((max (0+t) 0)^2-(max 0 0)^2)) =
        (fun t : ℝ => max t 0) := by
      funext t
      simp only [zero_add,smul_eq_mul,max_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
      rcases le_or_gt t 0 with ht|ht
      · rw [max_eq_right ht]; ring
      · rw [max_eq_left ht.le]; field_simp
    rw [e,max_self,mul_zero]
    have c : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    have b : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] (0:ℝ)) (𝓝 (max (0:ℝ) 0)) :=
      c.continuousWithinAt
    rw [max_self] at b
    exact b
  · rw [max_eq_left r.le]
    have d : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      apply ((hasDerivAt_id' x).pow 2).congr_deriv
      norm_num
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds r] with y hy
    exact congrArg (· ^ 2) (max_eq_left (show 0 ≤ y from le_of_lt hy))

theorem cut_deriv {f : ℝ → ℝ} {v t : ℝ} (d : HasDerivAt f v t) :
    HasDerivAt (fun r => (max (f r-1/2) 0)^2) (2*max (f t-1/2) 0*v) t :=
  (positive_square _).comp t (d.sub_const (1/2))

namespace Window
def dot (w : Window) (m : Motion) (t s : ℝ) := w.du s*m.v t s-w.η s*m.F t s
end Window

def Motion.track (m : Motion) (w : ℝ → Window) : Track := ⟨m.p,m.L,w⟩

/-- A scalar observation attached to a moving curve. Only its own chain
rule and the spatial bounds are required in addition to the free flow. -/
structure Watch (m : Motion) (w : ℝ → Window) (S a : ℝ) : Prop extends Flow m S where
  win : ∀ t ∈ Icc 0 S, Valid (m.p t) (w t) (m.L t) a
  cu : Joint (fun t => (w t).u)
  cdu : Joint (fun t => (w t).du)
  cn : Joint (fun t => (w t).η)
  move : ∀ t ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => (w r).u (q*m.L r))
    ((w t).dot m t (q*m.L t)) t

namespace Watch
variable {m : Motion} {w : ℝ → Window} {S a : ℝ} (h : Watch m w S a)
include h

theorem cdot : Joint (fun t => (w t).dot m t) :=
  (h.cdu.mul h.cv).sub (h.cn.mul h.cF)
theorem cW : Joint (fun t => (w t).W) := h.cu.pow 3
theorem cQ : Joint (fun t => (w t).Q) := (h.cu.sub continuous_const).max continuous_const

theorem cP : Continuous (m.track w).P :=
  (c_period h.cL (f:=fun t s => (w t).W s*m.K t s^2) (h.cW.mul (h.ck.pow 2))).div_const 2
theorem cZ : Continuous (m.track w).Z :=
  c_period h.cL (f:=fun t s => (w t).W s*m.F t s^2) (h.cW.mul (h.cF.pow 2))
theorem cJ : Continuous (m.track w).J :=
  c_period h.cL (f:=fun t => (w t).φ) (h.cQ.pow 2)

end Watch

end

end MigrationGeometry.Stress
