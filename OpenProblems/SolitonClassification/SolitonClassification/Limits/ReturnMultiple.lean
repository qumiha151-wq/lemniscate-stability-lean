import SolitonClassification.Limits.UniqueRational

/-! # A closed period is a whole number of least support periods, with additive real angles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem multiple_lap {p : Profile} {g : p.slow.Chart} {v w : ℝ}
    (a : p.Runs g v 1) {n : ℕ} (b : p.Runs g w n) : w=n*v := by
  have i (x : ℝ) : g.time (x+p.slow.step)=g.time x+v := by
    simpa only [Nat.cast_one,one_mul] using a.translate x
  exact add_left_cancel ((b.translate 0).symm.trans (repeat_angle i n 0))

theorem rotation_integral (p : Profile) (g : p.slow.Chart) : spin p.rotation=1 := by
  have i := p.direction_sub (g.live 0) (g.live (0+p.length))
  have v : p.slow.e (0+p.length)=p.slow.e 0 := by
    simpa only [Motion.e,Motion.w] using
      congrArg (fun z : ℂ => z/(‖z‖:ℂ)) (p.stress_closed 0)
  rw [p.physical_step,add_sub_cancel_left,v] at i
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp ((p.slow.e_unit (g.live 0)).trans_ne one_ne_zero))
    (i.symm.trans (one_mul _).symm)

theorem Returns.rational {p : Profile} {t : ℝ} (a : Returns p t) (g : p.slow.Chart) :
    ∃ (n : ℕ) (m : ℤ), 0<n ∧ n*t=m*(2*π) ∧ p.rotation=m*(2*π) ∧
      ∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=2*n := by
  obtain ⟨u,i,rfl⟩ := a.runs g
  obtain ⟨n,k⟩ := p.runs p.lap g
  obtain ⟨m,v⟩ := spin_integral.mp (rotation_integral p g)
  have j := p.physical_step 0
  rw [multiple_lap i k,repeat_angle (p.heading_step i.lap) n] at j
  refine ⟨n,m,k.positive,(add_left_cancel j).trans v,v,fun s => ?_⟩
  have e := (k.anywhere Subset.rfl (fun _ h => h.1) s).2
  rwa [Profile.length,mul_div_cancel₀ _ p.Ap.ne'] at e

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.multiple_lap
#print axioms ClosedSimilarity.Limits.Branch.Returns.rational
