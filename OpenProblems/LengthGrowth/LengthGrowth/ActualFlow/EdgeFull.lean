import LengthGrowth.ActualFlow.EdgeLinearTrace
import LengthGrowth.ActualFlow.EdgeSpatial

/-! Both charts have continuous spatial traces at every time, with
a zero initial trace for the right chart. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

open Matching Quarter
variable {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ}

theorem Chart.real_input (c : Chart A η) (g : Forcing)
    (hg : ∀ᵐ t ∂half, realH (g t) = g t) : Response A η g (c.P g) (c.Q g) := by
  have h := c.eq g
  rw [realLoad_eq hg] at h
  exact h

theorem Chart.trace_eq (c : Chart A η) (g : Forcing) (s t : ℝ) :
    c.U t g 0 - c.U s g 0 = ∫ r in s..t, rateFn η (c.P g) (c.Q g) r := by
  obtain ⟨W,hc,ha,hi⟩ := (c.eq g).primitive
  have he : (fun r => c.U r g 0) = W := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ ((continuous_apply 0).comp (c.trace g).1) hc
    filter_upwards [(c.trace g).2,ha] with r hr ha'
    exact (hr 0).trans ha'.symm
  rw [← he] at hi
  exact hi s t

theorem Chart.initial (c : Chart evenA η) (hη : η ≤ 7/16) (t : ℝ) (ht : t ≤ 0) :
    c.U t = 0 :=
  ContinuousLinearMap.ext fun g => (c.trace g).initial (c.eq g) hη t ht

theorem Chart.spatial (c : Chart A η) (hv : ∀ d : V, Compatible d.val)
    (g : Forcing) (t : ℝ) (i : Fin 2) :
    rep (c.U t g i.castSucc) (c.U t g i.succ) =ᵐ[half] ⇑(c.U t g i.castSucc) :=
  (c.trace g).spatial hv t i

theorem full_charts :
    ∃ (a : Profile) (K : D →L[ℂ] H), Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧ Realization a K ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        ∃ (c : Chart (farL a.w + K) η) (r : Chart evenA η),
          (∀ g t, rep (c.U t g 0) (c.U t g 1) 0 = 0) ∧
          (∀ g t, rep (r.U t g 1) (r.U t g 2) 0 = 0) ∧
          ∀ t, t ≤ 0 → r.U t = 0 := by
  obtain ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,hg⟩ := matched_solvers
  refine ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,fun ε he => ?_⟩
  obtain ⟨η,hp,hu,hb,hl,hr⟩ := hg ε he
  obtain ⟨c⟩ := hl.chart green_left
  obtain ⟨r⟩ := hr.chart green_right
  exact ⟨η,hp,hu,hb,c,r,fun g => (c.trace g).odd_zero,
    fun g => (r.trace g).even_zero,r.initial (by linarith)⟩

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.full_charts
#print axioms LengthGrowth.RotatingFront.Rows.Edge.Chart.trace_eq
