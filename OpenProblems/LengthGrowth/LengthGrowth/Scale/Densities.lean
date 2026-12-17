import LengthGrowth.Scale.Chain

/-! Space and time derivatives of the local quantities. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def metricDensity (p : Arc V) (x : ℝ) := (p.read x).I (p.slope x)

namespace Motion
variable (m : Motion V)
def temporal (t x : ℝ) :=
  ((m.p t).read x).di ((m.p t).slope x) (m.rate t x) (m.mixed t x)
def current (t x : ℝ) :=
  ((m.p t).read x).Φ (m.rate t x) ((m.p t).P₀ x) ((m.p t).Q₀ x)
def spatial (t x : ℝ) :=
  ((m.p t).read x).dΦ ((m.p t).slope x) (m.rate t x) (m.mixed t x)
    ((m.p t).P₀ x) ((m.p t).Q₀ x) ((m.p t).loss x)
def pay (t x : ℝ) := m.spatial t x - m.temporal t x

theorem pay_eq (t x : ℝ) :
    let p := m.p t
    m.pay t x = (p.read x).charge (p.slope x) (m.mat t x) (p.P x) (p.Q x) (p.loss x) := by
  dsimp only
  rw [pay,spatial,temporal,Data.reduce,mat,Arc.P,Arc.Q,Data.charge_move]

end Motion

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem sound : Data.Sound p.read :=
  ⟨avg_cont cρ h.ce,avg_cont cρ h.cT,avg_cont cρ h.cR,avg_cont cρ₁ h.cR⟩
theorem sound_s : Data.Sound p.slope :=
  ⟨avg_cont cρ₁ h.ce,avg_cont cρ₁ h.cT,avg_cont cρ₁ h.cR,avg_cont cρ₂ h.cR⟩
theorem step [CompleteSpace V] (x : ℝ) : Data.Step p.read (p.slope x) x :=
  ⟨kρ.diff h.ce x,kρ.diff h.cT x,kρ.diff h.cR x,kρ₁.diff h.cR x⟩
theorem periodic : Function.Periodic p.read L := by
  intro x
  rw [Arc.read,Arc.read,avg_periodic h.pe,avg_periodic h.pT,
    avg_periodic h.pR,avg_periodic h.pR]
theorem periodic_s : Function.Periodic p.slope L := by
  intro x
  rw [Arc.slope,Arc.slope,avg_periodic h.pe,avg_periodic h.pT,
    avg_periodic h.pR,avg_periodic h.pR]
theorem pI : Function.Periodic (metricDensity p) L := by
  intro x
  rw [metricDensity,h.periodic,h.periodic_s]
  rfl

end Curve

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Flow
variable {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem sound : Data.Sound (fun z : ℝ × ℝ => (m.p z.1).read z.2) := by
  constructor
  · change Joint (fun t => avg ρ (m.e t))
    exact avg_joint cρ h.ce
  · change Joint (fun t => avg ρ ((m.p t).T))
    exact avg_joint cρ h.cT
  · change Joint (fun t => avg ρ ((m.p t).R))
    exact avg_joint cρ h.cR
  · change Joint (fun t => avg ρ₁ ((m.p t).R))
    exact avg_joint cρ₁ h.cR

theorem sound_s : Data.Sound (fun z : ℝ × ℝ => (m.p z.1).slope z.2) := by
  constructor
  · change Joint (fun t => avg ρ₁ (m.e t))
    exact avg_joint cρ₁ h.ce
  · change Joint (fun t => avg ρ₁ ((m.p t).T))
    exact avg_joint cρ₁ h.cT
  · change Joint (fun t => avg ρ₁ ((m.p t).R))
    exact avg_joint cρ₁ h.cR
  · change Joint (fun t => avg ρ₂ ((m.p t).R))
    exact avg_joint cρ₂ h.cR

theorem sound_t : Data.Sound (fun z : ℝ × ℝ => m.rate z.1 z.2) := by
  constructor
  · change Joint (fun t => avg ρ (m.en t))
    exact avg_joint cρ h.cEn
  · change Joint (fun t => avg ρ (m.Tt t))
    exact avg_joint cρ h.ctT
  · change Joint (fun t => avg ρ (m.Rt t))
    exact avg_joint cρ h.cRt
  · change Joint (fun t => avg ρ₁ (m.Rt t))
    exact avg_joint cρ₁ h.cRt

theorem sound_st : Data.Sound (fun z : ℝ × ℝ => m.mixed z.1 z.2) := by
  constructor
  · change Joint (fun t => avg ρ₁ (m.en t))
    exact avg_joint cρ₁ h.cEn
  · change Joint (fun t => avg ρ₁ (m.Tt t))
    exact avg_joint cρ₁ h.ctT
  · change Joint (fun t => avg ρ₁ (m.Rt t))
    exact avg_joint cρ₁ h.cRt
  · change Joint (fun t => avg ρ₂ (m.Rt t))
    exact avg_joint cρ₂ h.cRt

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem jointI : Joint (fun t => metricDensity (m.p t)) := h.sound.value h.sound_s
theorem jointIt : Joint m.temporal := h.sound.di h.sound_s h.sound_t h.sound_st
theorem jointFlux : Joint m.current := h.sound.flux h.sound_t
    (avg_joint cρ (f:=fun t y => (m.p t).flux y+(m.p t).v y*(m.p t).e y)
      (h.cφ.add (h.cv.mul h.ce))) (avg_joint cρ h.cXv)
theorem jointPay : Joint m.pay :=
  (h.sound.dflux h.sound_s h.sound_t h.sound_st
    (avg_joint cρ (f:=fun t y => (m.p t).flux y+(m.p t).v y*(m.p t).e y)
      (h.cφ.add (h.cv.mul h.ce))) (avg_joint cρ h.cXv)
    (avg_joint cρ h.cd)).sub h.jointIt

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable [CompleteSpace V] {m : Motion V} {S : ℝ} (h : Flow m S)
include h

omit [CompleteSpace V] in
theorem step_t (t : ℝ) (ht : t ∈ Ioo 0 S) (x : ℝ) :
    Data.Step (fun s => (m.p s).read x) (m.rate t x) t :=
  ⟨avg_time ht cρ h.ce h.cEn h.et x,avg_time ht cρ h.cT h.ctT h.tT x,
    avg_time ht cρ h.cR h.cRt h.Rt x,avg_time ht cρ₁ h.cR h.cRt h.Rt x⟩

omit [CompleteSpace V] in
theorem step_st (t : ℝ) (ht : t ∈ Ioo 0 S) (x : ℝ) :
    Data.Step (fun s => (m.p s).slope x) (m.mixed t x) t :=
  ⟨avg_time ht cρ₁ h.ce h.cEn h.et x,avg_time ht cρ₁ h.cT h.ctT h.tT x,
    avg_time ht cρ₁ h.cR h.cRt h.Rt x,avg_time ht cρ₂ h.cR h.cRt h.Rt x⟩

theorem step_ts (t x : ℝ) : Data.Step (m.rate t) (m.mixed t x) x :=
  ⟨kρ.diff (right h.cEn t) x,kρ.diff (right h.ctT t) x,
    kρ.diff (right h.cRt t) x,kρ₁.diff (right h.cRt t) x⟩

theorem time_density (t : ℝ) (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (fun s => metricDensity (m.p s) x) (m.temporal t x) t :=
  (h.step_t t ht x).density (h.step_st t ht x)
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun _ hs => (h.active hs).ready x)

theorem space_flux {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (m.current t) (m.spatial t x) x :=
  ((h.active ht).step x).flux (h.step_ts t x)
    (Eventually.of_forall (h.active ht).ready) (h.P_s ht x) (h.Q_s ht x)

end Flow

end

end LengthGrowth.Scale
