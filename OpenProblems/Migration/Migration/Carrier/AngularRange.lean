import Migration.Carrier.ArcIntegral

/-! # The midpoint and width of the lifted tangent angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def lo := sInf (A.θ '' cell)
def hi := sSup (A.θ '' cell)
def mid := (A.lo + A.hi)/2
def shifted (s : ℝ) := A.θ s - A.mid

theorem hasLo : ∃ s ∈ cell, A.θ s = A.lo ∧ ∀ r ∈ cell, A.lo ≤ A.θ r := by
  obtain ⟨s,u,k⟩ := cell_compact.exists_isMinOn ⟨0,left_mem⟩ A.ct.continuousOn
  have e : A.lo = A.θ s :=
    IsLeast.csInf_eq ⟨mem_image_of_mem _ u,by rintro _ ⟨r,v,rfl⟩; exact k v⟩
  exact ⟨s,u,e.symm,fun r v => e.trans_le (k v)⟩

theorem hasHi : ∃ s ∈ cell, A.θ s = A.hi ∧ ∀ r ∈ cell, A.θ r ≤ A.hi := by
  obtain ⟨s,u,k⟩ := cell_compact.exists_isMaxOn ⟨0,left_mem⟩ A.ct.continuousOn
  have e : A.hi = A.θ s :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem _ u,by rintro _ ⟨r,v,rfl⟩; exact k v⟩
  exact ⟨s,u,e.symm,fun r v => (k v).trans_eq e.symm⟩

theorem span_eq : A.span = A.hi - A.lo := by
  obtain ⟨x,u,h,a⟩ := A.hasHi
  obtain ⟨y,v,j,b⟩ := A.hasLo
  refine IsGreatest.csSup_eq ⟨⟨(x,y),⟨u,v⟩,congrArg₂ (·-·) h j⟩,?_⟩
  rintro _ ⟨z,w,rfl⟩
  exact sub_le_sub (a _ w.1) (b _ w.2)

theorem span_nn : 0 ≤ A.span := by
  rw [A.span_eq]
  exact sub_nonneg.mpr ((A.hasLo.choose_spec.2.2 0 left_mem).trans
    (A.hasHi.choose_spec.2.2 0 left_mem))

theorem interval (s : ℝ) : A.lo ≤ A.θ s ∧ A.θ s ≤ A.hi := by
  obtain ⟨x,u,e⟩ := A.pt.exists_mem_Ico period_pos s 0
  rw [zero_add] at u
  rw [e]
  exact ⟨A.hasLo.choose_spec.2.2 x (Ico_subset_Icc_self u),
    A.hasHi.choose_spec.2.2 x (Ico_subset_Icc_self u)⟩

theorem centered (s : ℝ) : |A.shifted s| ≤ A.span/2 := by
  rw [A.span_eq,shifted,mid,abs_le]
  constructor <;> linarith [(A.interval s).1,(A.interval s).2]

theorem shifted_cont : Continuous A.shifted := A.ct.sub continuous_const
theorem shifted_period : Function.Periodic A.shifted (2*π) :=
  fun s => by simp only [shifted,A.pt s]
theorem shifted_d (s : ℝ) : HasDerivAt A.shifted (A.σ s * A.k s) s := (A.dt s).sub_const _

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.hasHi
#print axioms MigrationGeometry.Carrier.Slice.span_eq
#print axioms MigrationGeometry.Carrier.Slice.centered
