import Migration.RestartTube

open Set
namespace MigrationGeometry.RestartTube

private theorem open_all {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    {s : Set (P × X)} (h : IsOpen s) : IsOpen {p | ∀ x, (p,x)∈s} := by
  classical
  have ok := (isClosedMap_fst_of_compactSpace sᶜ h.isClosed_compl).isOpen_compl
  convert ok using 1
  ext p
  simp [Set.mem_image,Prod.exists]

private theorem closed_some {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    {s : Set (P × X)} (h : IsClosed s) : IsClosed {p | ∃ x, (p,x)∈s} := by
  have ok := isClosedMap_fst_of_compactSpace s h
  convert ok using 1
  ext p
  simp [Set.mem_image,Prod.exists]

private theorem open_some {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {s : Set (P × X)} (h : IsOpen s) : IsOpen {p | ∃ x, (p,x)∈s} := by
  convert isOpenMap_fst s h using 1
  ext p
  simp [Set.mem_image,Prod.exists]

private theorem closed_all {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {s : Set (P × X)} (h : IsClosed s) : IsClosed {p | ∀ x, (p,x)∈s} := by
  classical
  have ok := (open_some h.isOpen_compl).isClosed_compl
  convert ok using 1
  ext p
  simp

variable {P Q A X : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace X] [CompactSpace Q] [CompactSpace A] [CompactSpace X]

/-- A separate alignment phase may be chosen at each launch. The set of
parameters satisfying the strict box test is open and the weak box test is closed. -/
theorem aligned_boxes (e : ((P × Q) × A) × X → ℝ) (h : Continuous e) :
    IsOpen {p | ∀ q, ∃ a, ∀ x, e (((p,q),a),x)<1} ∧
    IsClosed {p | ∀ q, ∃ a, ∀ x, e (((p,q),a),x)≤1} := by
  exact ⟨open_all (open_some (open_all (isOpen_lt h continuous_const))),
    closed_all (closed_some (closed_all (isClosed_le h continuous_const)))⟩

/-- Only relative openness and closedness on the physical time slab are
needed. At the first failing time every earlier physical time is available. -/
theorem interval_improvement {l r : ℝ} {U C : Set ℝ}
    (badClosed : IsClosed (Icc l r \ U)) (weakClosed : IsClosed (Icc l r ∩ C))
    (weak : U⊆C) (start : l∈U)
    (improve : ∀ t∈Icc l r, Ico l t⊆U → t∈C → t∈U) : Icc l r⊆U := by
  intro t ht
  by_contra bad
  have ne : (Icc l r \ U).Nonempty := ⟨t,ht,bad⟩
  have compact := isCompact_Icc.of_isClosed_subset badClosed Set.sdiff_subset
  obtain ⟨p,hp,first⟩ := compact.exists_isMinOn ne continuous_id.continuousOn
  have past : Ico l p⊆U := by
    intro u hu
    by_contra no
    exact (not_le_of_gt hu.2) (first (show u∈Icc l r \ U from ⟨⟨hu.1,hu.2.le.trans hp.1.2⟩,no⟩))
  have lt : l<p := hp.1.1.lt_of_ne (by intro eq; exact hp.2 (eq ▸ start))
  have sub : Ico l p⊆Icc l r ∩ C :=
    fun u hu => ⟨⟨hu.1,hu.2.le.trans hp.1.2⟩,weak (past hu)⟩
  have edge : p∈closure (Ico l p) := by rw [closure_Ico lt.ne]; exact ⟨lt.le,le_rfl⟩
  exact hp.2 (improve p hp.1 past ((closure_minimal sub weakClosed) edge).2)

def strictAligned (e : ((ℝ × Q) × A) × X → ℝ) (t : ℝ) : Prop :=
  ∀ q, ∃ a, ∀ x, e (((t,q),a),x)<1

def weakAligned (e : ((ℝ × Q) × A) × X → ℝ) (t : ℝ) : Prop :=
  ∀ q, ∃ a, ∀ x, e (((t,q),a),x)≤1

/-- The strict box estimate holds throughout a slab if at each candidate
first exit the closed-box analytic estimate supplies an improved alignment.
Continuity is assumed only on the actual, closed physical time interval. -/
theorem aligned_physical_slab {l r : ℝ} (e : ((ℝ × Q) × A) × X → ℝ)
    (hc : Continuous (fun z : ((Icc l r × Q) × A) × X =>
        e (((z.1.1.1.val,z.1.1.2),z.1.2),z.2)))
    (initial : strictAligned e l)
    (step : ∀ t∈Icc l r, (∀ u∈Ico l t, strictAligned e u) →
      weakAligned e t → strictAligned e t) : ∀ t∈Icc l r, strictAligned e t := by
  let U : Set ℝ := {t | strictAligned e t}
  let C : Set ℝ := {t | weakAligned e t}
  obtain ⟨ho,hc'⟩ := aligned_boxes _ hc
  have op : IsOpen ((Subtype.val : Icc l r → ℝ) ⁻¹' U) := ho
  have cl : IsClosed ((Subtype.val : Icc l r → ℝ) ⁻¹' C) := hc'
  have b := isClosed_Icc.isClosedMap_subtype_val _ op.isClosed_compl
  have c := isClosed_Icc.isClosedMap_subtype_val _ cl
  rw [←Set.preimage_compl,Subtype.image_preimage_val] at b
  rw [Subtype.image_preimage_val] at c
  apply interval_improvement (U:=U) (C:=C) b c _ initial
  · intro t ht prev wt
    exact step t ht (fun _ hu=>prev hu) wt
  · intro t ht q
    obtain ⟨a,ha⟩ := ht q
    exact ⟨a,fun x=>(ha x).le⟩

end MigrationGeometry.RestartTube
#print axioms MigrationGeometry.RestartTube.aligned_physical_slab
