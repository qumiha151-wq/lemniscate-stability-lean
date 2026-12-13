import Migration.ClockworkLength

open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes

/-- A single phase works on the whole spatial period. -/
def Align (D : (ℝ × ℝ) → ℝ → ℝ → ℝ) (R : ℝ → ℝ → Prop) (z : ℝ × ℝ) : Prop :=
  ∃ θ ∈ Icc 0 period, ∀ x ∈ Icc 0 period, R (D z θ x) 1

theorem open_align (D : (ℝ × ℝ) → ℝ → ℝ → ℝ)
    (h : Continuous (fun u : ((ℝ × ℝ) × ℝ) × ℝ => D u.1.1 u.1.2 u.2)) :
    IsOpen {z | Align D (· < ·) z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨θ,hθ,hz⟩
  have op : IsOpen {u : (ℝ × ℝ) × ℝ | D u.1 θ u.2 < 1} :=
    isOpen_lt (h.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      continuous_const
  have sub : ({z} : Set (ℝ × ℝ)) ×ˢ Icc (0:ℝ) period ⊆
      {u : (ℝ × ℝ) × ℝ | D u.1 θ u.2 < 1} := by
    rintro ⟨w,x⟩ ⟨hw,hx⟩
    have e : w = z := hw
    exact e.symm ▸ hz x hx
  obtain ⟨U,V,oU,_,hzU,hV,w⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  exact ⟨U,fun y hy => ⟨θ,hθ,fun x hx => w (show (y,x) ∈ U ×ˢ V from ⟨hy,hV hx⟩)⟩,
    oU,hzU (mem_singleton z)⟩

theorem closed_align (D : (ℝ × ℝ) → ℝ → ℝ → ℝ)
    (h : Continuous (fun u : ((ℝ × ℝ) × ℝ) × ℝ => D u.1.1 u.1.2 u.2)) :
    IsClosed {z | Align D (· ≤ ·) z} := by
  let S := ⋂ x ∈ Icc (0:ℝ) period, {u : (ℝ × ℝ) × Icc (0:ℝ) period |
    D u.1 u.2.val x ≤ 1}
  have cl : IsClosed S := by
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    exact h.comp ((continuous_fst.prodMk continuous_snd.subtype_val).prodMk continuous_const)
  have eq : {z | Align D (· ≤ ·) z} = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨θ,hθ,hz⟩
      exact ⟨(z,⟨θ,hθ⟩),mem_iInter₂.mpr hz,rfl⟩
    · rintro ⟨⟨w,θ⟩,hw,rfl⟩
      unfold S at hw
      rw [mem_iInter₂] at hw
      exact ⟨θ.val,θ.property,hw⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cl

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.open_align
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.closed_align
