import PenalizedMigration.BasinRead

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! A strict crossing is a neighbourhood condition. Only the compact
period is tested here. Periodicity is imposed later on geometric data. -/

abbrev Label := ℂ × ℝ × Data
abbrev Record (h : ℝ) := ℂ × ℝ × State h

variable {h : ℝ}

def signs (hh : 0<h) (q : Record h) : Prop :=
  ∀ x ∈ Icc (0:ℝ) period, 0 < (screen hh q.1 q.2.1 q.2.2 0 x).im ∧
    (screen hh q.1 q.2.1 q.2.2 h x).im < 0

theorem signs_near (hh : 0<h) {q : Record h} (p : signs hh q) :
    ∀ᶠ y in 𝓝 q, signs hh y := by
  let Y := fun t (z : Record h × ℝ) =>
    (screen hh z.1.1 z.1.2.1 z.1.2.2 t z.2).im
  have c (t : ℝ) : Continuous (Y t) :=
    Complex.continuous_im.comp (screen_cont hh continuous_fst.fst continuous_fst.snd.fst
      continuous_fst.snd.snd continuous_const continuous_snd)
  let W := {z | 0 < Y 0 z} ∩ {z | Y h z < 0}
  have op : IsOpen W :=
    (isOpen_lt continuous_const (c 0)).inter (isOpen_lt (c h) continuous_const)
  have sub : ({q} : Set (Record h)) ×ˢ Icc (0:ℝ) period ⊆ W := by
    rintro ⟨a,x⟩ ⟨e,hx⟩
    have f : a = q := e
    subst a
    exact p x hx
  obtain ⟨U,V,oU,_,inq,ivs,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  filter_upwards [oU.mem_nhds (inq (mem_singleton q))] with y hy
  exact fun x hx => inc (show (y,x) ∈ U ×ˢ V from ⟨hy,ivs hx⟩)

def run (hh : 0<h) (q : Label) (u : ℝ) : Record h :=
  (q.1,q.2.1,solve hh (start q.2.2 u))

def good (hh : 0<h) (q : Label) (u : ℝ) : Prop :=
  Reachable hh (start q.2.2 u) ∧ signs hh (run hh q u)

theorem window (hh : 0<h) {q : Label} (p : good hh q 0) :
    ∃ d : ℝ, 0<d ∧ ∀ b : Label, dist b q < d → ∀ u : ℝ, |u| < d → good hh b u := by
  let L := fun a : Label × ℝ => start a.1.2.2 a.2
  have c : Continuous L :=
    continuous_fst.snd.snd.prodMk (continuous_snd.smul continuous_const)
  have cv : ContinuousAt (solve hh) (L (q,(0:ℝ))) := p.1.near.1.continuousAt
  have c' : ContinuousAt (fun a : Label × ℝ => run hh a.1 a.2) (q,0) :=
    continuous_fst.fst.continuousAt.prodMk (continuous_fst.snd.fst.continuousAt.prodMk
      (cv.comp (c.continuousAt (x:=(q,0)))))
  have e : ∀ᶠ a : Label × ℝ in 𝓝 (q,(0:ℝ)), good hh a.1 a.2 :=
    ((c.continuousAt (x:=(q,0))).eventually p.1.near.2).and
      (c'.eventually (signs_near hh p.2))
  obtain ⟨d,pos,ball⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨d,pos,fun b hb u hu => ball (show (b,u) ∈ Metric.ball (q,(0:ℝ)) d from ?_)⟩
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt hb hu

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.signs_near
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.window
