import Migration.Stress.Conservation

/-! Both flux identities for an actual free flow. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

namespace Window
variable (w : Window) (m : Motion)
def weighted (t s : ℝ) := w.W s*m.K t s^2/2
def materialW (t s : ℝ) := 3*w.u s^2*w.dot m t s*m.K t s^2/2+w.W s*m.K t s*m.kt t s
def fluxP (t s : ℝ) := w.W s*m.flux t s+w.dW s*(m.K t s*m.F t s)
def fluxDs (t s : ℝ) := w.W s*m.dFlux t s+
  w.dW s*(m.flux t s+m.Ks t s*m.F t s+m.K t s*m.Fs t s)+
  w.ddW s*(m.K t s*m.F t s)
end Window

namespace Watch
variable {m : Motion} {w : ℝ → Window} {S a : ℝ} (h : Watch m w S a)
include h

theorem dFluxP {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    HasDerivAt ((w t).fluxP m t) ((w t).fluxDs m t s) s := by
  have z := Ioo_subset_Icc_self ht
  have b := h.win t z
  apply (((b.W_deriv s).mul (h.flux_s z s)).add
    ((b.dW_deriv s).mul (((m.p t).d0 s).mul (h.df t z s)))).congr_deriv
  dsimp only [Pi.mul_apply,Window.fluxDs,Motion.K,Motion.Ks]
  ring

theorem periodic_fluxP {t : ℝ} (ht : t ∈ Ioo 0 S) :
    (w t).fluxP m t (m.L t) = (w t).fluxP m t 0 := by
  have z := Ioo_subset_Icc_self ht
  have b := h.win t z
  have e : Function.Periodic ((w t).fluxP m t) (m.L t) := by
    intro s
    simp only [Window.fluxP,Window.W,Window.dW,Motion.K,Motion.F,
      b.pu s,b.pdu s,h.periodic_flux z s,b.period s,b.F s]
  simpa using e 0

theorem cFluxDs {t : ℝ} (ht : t ∈ Ioo 0 S) :
    Continuous ((w t).fluxDs m t) := by
  have z := Ioo_subset_Icc_self ht
  have b := h.win t z
  have c : Continuous (m.flux t) := continuous_iff_continuousAt.mpr fun s => (h.flux_s z s).continuousAt
  have k : Continuous (m.Fs t) := continuous_iff_continuousAt.mpr fun s => (h.df' t z s).continuousAt
  let p := m.p t
  exact ((b.cW.mul (h.cFlux ht)).add
    (b.cdW.mul ((c.add (p.cdk.mul p.cF)).add (p.ck.mul k)))).add
    (b.cddW.mul (p.ck.mul p.cF))

theorem p_conserve {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    m.Lt t*(w t).weighted m t s + m.L t*(w t).materialW m t s =
      m.L t*((w t).rate (m.p t) s+(w t).fluxDs m t s) := by
  have q := h.conservation ht s
  unfold Window.weighted Window.materialW Window.rate Window.mixed Window.fluxDs
    Window.dot Motion.flux
  simp only [Window.nW,Window.dW,Motion.F,Motion.Ks,Motion.K] at q ⊢
  linear_combination (w t).W s * q

theorem dP {t : ℝ} (ht : t ∈ Ioo 0 S) :
    HasDerivAt (m.track w).P ((m.track w).rate t) t := by
  let f := fun u => (w u).weighted m u
  let ft := fun u => (w u).materialW m u
  have cf : Joint f := (h.cW.mul (h.ck.pow 2)).div_const 2
  have ct : Joint ft := (((((h.cu.pow 2).const_mul 3).mul h.cdot).mul (h.ck.pow 2)).div_const 2).add
    ((h.cW.mul h.ck).mul h.ckt)
  have d (u : ℝ) (hu : u ∈ Ioo 0 S) (q : ℝ) :
      HasDerivAt (fun r => mat m.L f r q) (mat m.L ft u q) u := by
    apply ((((h.move u hu q).pow 3).mul ((h.dK u hu q).pow 2)).div_const 2).congr_deriv
    norm_num [mat,ft,Window.materialW,Window.W]
    ring
  have e : (m.track w).P = fun u => ∫ s in (0:ℝ)..m.L u, f u s := by
    funext u
    dsimp only [f,Window.weighted,Motion.K,Motion.track,Track.P,Window.P]
    rw [intervalIntegral.integral_div]
  rw [e]
  exact period_deriv ht h.cL h.cLt cf ct h.dl d (h.win t (Ioo_subset_Icc_self ht)).crate
    (h.cFluxDs ht) (h.dFluxP ht) (h.periodic_fluxP ht) (h.p_conserve ht)

end Watch

end

section

open Real MeasureTheory
open scoped Interval

namespace Window
variable (w : Window) (m : Motion)

def materialJ (t s : ℝ) := 2*w.Q s * w.dot m t s
def fluxJ (t s : ℝ) := m.v t s * w.φ s
def fluxJs (t s : ℝ) := m.vs t s * w.φ s + m.v t s*(2*w.Q s*w.du s)

end Window

namespace Watch
variable {m : Motion} {w : ℝ → Window} {S a : ℝ} (h : Watch m w S a)
include h

theorem j_conserve {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    m.Lt t*(w t).φ s + m.L t*(w t).materialJ m t s =
      m.L t*((w t).pace (m.p t) s+(w t).fluxJs m t s) := by
  rw [← (h.first_law ht s).1]
  unfold Window.materialJ Window.dot Window.pace Window.edge Window.fluxJs Window.nφ
    Motion.F Motion.K
  ring

theorem dJ {t : ℝ} (ht : t ∈ Ioo 0 S) :
    HasDerivAt (m.track w).J ((m.track w).pace t) t := by
  let f := fun u => (w u).φ
  let ft := fun u => (w u).materialJ m u
  have cf : Joint f := h.cQ.pow 2
  have ct : Joint ft := (h.cQ.const_mul 2).mul h.cdot
  have d (u : ℝ) (hu : u ∈ Ioo 0 S) (q : ℝ) :
      HasDerivAt (fun r => mat m.L f r q) (mat m.L ft u q) u :=
    cut_deriv (h.move u hu q)
  have z := Ioo_subset_Icc_self ht
  have b := h.win t z
  have cv : Continuous (m.v t) := h.cv.comp (continuous_const.prodMk continuous_id)
  have c : Continuous ((w t).fluxJs m t) :=
    ((h.cv_s ht).mul b.cφ).add (cv.mul ((b.cQ.const_mul 2).mul b.cdu))
  have dp (s : ℝ) : HasDerivAt ((w t).fluxJ m t) ((w t).fluxJs m t s) s := by
    apply ((h.dv t z s).mul (cut_deriv (b.d0 s))).congr_deriv
    dsimp [Window.fluxJs,Window.φ,Window.Q]
  have hp : Function.Periodic ((w t).fluxJ m t) (m.L t) := by
    intro s
    simp only [Window.fluxJ,Window.φ,Window.Q,h.pv t z s,b.pu s]
  have pe : (w t).fluxJ m t (m.L t) = (w t).fluxJ m t 0 := by simpa using hp 0
  exact period_deriv ht h.cL h.cLt cf ct h.dl d b.cpace c dp pe (h.j_conserve ht)

/-- The three balance laws are consequences of the velocity equation. -/
theorem balance : Balance (m.track w) S a :=
  ⟨h.dur,h.win,h.toFlow.cE.continuousOn,h.cP.continuousOn,h.cJ.continuousOn,h.cZ,
   fun _ ht => h.energy_law ht,fun _ ht => h.dP ht,fun _ ht => h.dJ ht⟩

end Watch

end

end MigrationGeometry.Stress
