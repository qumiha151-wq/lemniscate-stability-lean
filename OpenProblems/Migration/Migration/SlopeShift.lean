import Migration.SlopeCost

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Uniform distance up to one change of the origin, on the whole line. -/
def Shifted (f g : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ θ : ℝ, ∀ x : ℝ, |f x - g (x+θ)| ≤ d

variable {f g h : ℝ → ℝ} {c d : ℝ}

theorem Shifted.refl (f : ℝ → ℝ) : Shifted f f 0 :=
  ⟨0,by simp⟩

theorem Shifted.mono (a : Shifted f g c) (le : c ≤ d) : Shifted f g d := by
  obtain ⟨θ,b⟩ := a
  exact ⟨θ,fun x => (b x).trans le⟩

theorem Shifted.trans (a : Shifted f g c) (b : Shifted g h d) :
    Shifted f h (c+d) := by
  obtain ⟨θ,u⟩ := a
  obtain ⟨φ,v⟩ := b
  refine ⟨θ+φ,fun x => ?_⟩
  rw [← add_assoc]
  exact (abs_sub_le _ (g (x+θ)) _).trans (add_le_add (u x) (v (x+θ)))

theorem Shifted.phase (a : Shifted f g c) (p : Function.Periodic g period) :
    ∃ θ ∈ Icc 0 period, ∀ x, |f x - g (x+θ)| ≤ c := by
  obtain ⟨θ,u⟩ := a
  have per : Function.Periodic (fun θ : ℝ => fun x : ℝ => g (x+θ)) period := by
    intro v
    funext x
    dsimp only
    rw [← add_assoc,p]
  obtain ⟨φ,hφ,e⟩ := per.exists_mem_Ico₀ period_pos θ
  refine ⟨φ,Ico_subset_Icc_self hφ,?_⟩
  intro x
  change (fun x => g (x+θ)) = (fun x => g (x+φ)) at e
  rw [← congrFun e x]
  exact u x

theorem closed_shift {F : ℝ → ℝ → ℝ} (cf : Continuous (Function.uncurry F))
    {B : ℝ → ℝ} (cb : Continuous B) :
    IsClosed {z : ℝ × ℝ | ∃ θ ∈ Icc 0 period, ∀ x : ℝ,
      |F z.2 x - F z.1 (x+θ)| ≤ B z.2-B z.1} := by
  let S := ⋂ x : ℝ, {u : (ℝ × ℝ) × Icc (0:ℝ) period |
    |F u.1.2 x - F u.1.1 (x+u.2.val)| ≤ B u.1.2-B u.1.1}
  have cl : IsClosed S := by
    refine isClosed_iInter fun x => isClosed_le ?_ ?_
    · exact ((cf.comp (continuous_fst.snd.prodMk continuous_const)).sub
        (cf.comp (continuous_fst.fst.prodMk (continuous_const.add
          continuous_snd.subtype_val)))).abs
    · exact (cb.comp continuous_fst.snd).sub (cb.comp continuous_fst.fst)
  have eq : {z : ℝ × ℝ | ∃ θ ∈ Icc 0 period, ∀ x : ℝ,
      |F z.2 x - F z.1 (x+θ)| ≤ B z.2-B z.1} = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨θ,hθ,hz⟩
      exact ⟨(z,⟨θ,hθ⟩),mem_iInter.mpr hz,rfl⟩
    · rintro ⟨⟨w,θ⟩,hw,rfl⟩
      unfold S at hw
      rw [mem_iInter] at hw
      exact ⟨θ.val,θ.property,hw⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cl

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Shifted.refl
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Shifted.mono
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Shifted.trans
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Shifted.phase
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.closed_shift
