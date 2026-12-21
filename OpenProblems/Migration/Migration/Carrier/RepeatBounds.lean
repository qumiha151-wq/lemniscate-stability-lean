import Migration.Carrier.ProfilePeriods

/-! # Recover global bounds including all derivatives from one box by translation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {F : Type*} {f : (ℝ × ℝ × ℝ) → F}

structure Repeats (f : (ℝ × ℝ × ℝ) → F) : Prop where
  fast : ∀ t a, Function.Periodic (fun x => f (x,t,a)) (2*π)
  slow : ∀ x t, Function.Periodic (fun a => f (x,t,a)) (2*π)

theorem Repeats.pick (h : Repeats f) {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (x a : ℝ) :
    ∃ q ∈ box J, f (x,t,a) = f q := by
  obtain ⟨u,p,b⟩ := (h.fast t a).exists_mem_Ico Real.two_pi_pos x 0
  obtain ⟨v,q,c⟩ := (h.slow u t).exists_mem_Ico Real.two_pi_pos a 0
  rw [zero_add] at p q
  exact ⟨(u,t,v),⟨Ico_subset_Icc_self p,ht,Ico_subset_Icc_self q⟩,b.trans c⟩

theorem Repeats.comp (h : Repeats f) {G : Type*} (g : F → G) : Repeats (g ∘ f) :=
  ⟨fun t a => (h.fast t a).comp g,fun x t => (h.slow x t).comp g⟩

theorem Repeats.jets [NormedAddCommGroup F] [NormedSpace ℝ F] (h : Repeats f) (k : ℕ) :
    Repeats (iteratedFDeriv ℝ k f) := by
  have shift (s : ℝ × ℝ × ℝ) (e : ∀ q, f (q+s) = f q) (p : ℝ × ℝ × ℝ) :
      iteratedFDeriv ℝ k f (p+s) = iteratedFDeriv ℝ k f p := by
    rw [← iteratedFDeriv_comp_add_right,show (fun q => f (q+s)) = f from funext e]
  constructor
  · intro t a x
    have r := shift (2*π,0,0) (by
      rintro ⟨u,v,w⟩
      simpa using h.fast v w u) (x,t,a)
    simpa using r
  · intro x t a
    have r := shift (0,0,2*π) (by
      rintro ⟨u,v,w⟩
      simpa using h.slow u v w) (x,t,a)
    simpa using r

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Repeats.pick
#print axioms MigrationGeometry.Carrier.Modulation.Repeats.comp
#print axioms MigrationGeometry.Carrier.Modulation.Repeats.jets
