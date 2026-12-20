import SolitonClassification.Reflection.CompactFlights

/-! # The speed wave extends continuously through the averaging limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Timing
open Axes Oval

variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem input_domain (u : Domain) : input a P u∈region := by
  obtain ⟨n,y⟩ := u
  induction n using ENat.recTopCoe with
  | top => exact (reference_solves s.ratio.1 (quarterMass a)).domain y y.property
  | coe n => exact (P n).hits.ode.domain y y.property

omit s in
def wave (v : Input) := √(v.2.2.1.1) • clock v

omit s in
def density (a x : ℝ) := quarterMass a/√(baseline a x)

theorem speed_path :
    ∃ V : Path Wave, (∀ x∈Icc (0:ℝ) 1, ∀ θ, atPhase (slice V ⊤ x) θ=density a x) ∧
      ∀ (j : ℕ) (x : ℝ), x∈Icc (0:ℝ) 1 →
        atPhase (slice V j x) (phase (P j).j*x)=(P j).speed x/(X j).A := by
  obtain ⟨u,k,h⟩ := extend (true_scale s)
  have c : Continuous (wave ∘ input a P) :=
    (input_c s).snd.snd.fst.fst.sqrt.smul
      (clock_cd.continuousOn.comp_continuous (input_c s) (input_domain s))
  let V : Path Wave := ⟨fun t => u t.1 • wave (input a P t),
    (u.continuous.comp continuous_fst).smul c⟩
  refine ⟨V,fun x i θ => ?_,fun j x i => ?_⟩
  · rw [slice]
    change atPhase (u ⊤ • wave (input a P (⊤,clip x))) θ=_
    rw [k,one_smul,wave,at_scale,clock_at (input_domain s _),input,clip,projIcc_of_mem zero_le_one i]
    change √(baseline a x)*(quarterMass a/atPhase (constant (baseline a x)+
      (0:ℝ) • fast _ _) θ)=_
    rw [zero_smul,add_zero,show atPhase (constant (baseline a x)) θ=baseline a x from rfl,density]
    have p : 0<baseline a x := width_pos s.ratio.1 _
    have r := Real.sq_sqrt p.le
    field_simp
    linear_combination quarterMass a*r
  rw [slice]
  change atPhase (u j • wave (input a P (j,clip x))) _=_
  rw [h,at_scale,wave,at_scale,clock_at (input_domain s _),input,clip,projIcc_of_mem zero_le_one i]
  let p := P j
  change p.R/(X j).A*(√((asArc p.z p.j).w x)*factor p.z p.j p.H x)=p.speed x/(X j).A
  rw [Journey.speed,Journey.amp,Journey.m,p.hits.moving_eq i,Journey.arc,
    (Hits.w_match p.z p.j).agrees i]
  ring

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.speed_path
