import Migration.ContinuationCanonical

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate Flow

/-- Time restriction and pointwise replacement on the closed interval.
A neighborhood of each interior time lies in the replacement interval. -/
theorem ElasticSlab.restrict_eq {γ : ℝ → ℂ} {T H : ℝ}
    {X Y : ℝ → ℝ → ℂ} {A B : ℝ → ℝ → ℝ} (slab : ElasticSlab γ H X A)
    (ht : 0 < T) (hH : T ≤ H)
    (same : ∀ t ∈ Icc 0 T, Y t = X t ∧ B t = A t) : ElasticSlab γ T Y B := by
  obtain ⟨_, start, cont, regular, vel⟩ := slab
  have sub : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc le_rfl hH
  refine ⟨ht, (same 0 ⟨le_rfl,ht.le⟩).1.trans start, ?_, ?_, ?_⟩
  · have cc : Continuous (fun z : Icc 0 T × ℝ =>
        (⟨z.1.val, sub z.1.property⟩ : Icc 0 H)) :=
      (continuous_subtype_val.comp continuous_fst).subtype_mk _
    apply (cont.comp (cc.prodMk continuous_snd)).congr
    intro z
    exact congrFun (same _ z.1.property).1.symm z.2
  · intro t h
    rw [(same _ h).1]
    exact regular _ (sub h)
  · intro t h x
    have e := same _ (Ioo_subset_Icc_self h)
    rw [e.2, e.1]
    apply (vel t ⟨h.1,h.2.trans_le hH⟩ x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
    exact congrFun (same _ (Ioo_subset_Icc_self hs)).1 x

/-- A compatible, cofinal sequence of slabs determines one map and one
tangential velocity on all positive times. Deadlines need not be monotone. -/
theorem slab_union {γ : ℝ → ℂ} {H : ℕ → ℝ}
    {X : ℕ → ℝ → ℝ → ℂ} {A : ℕ → ℝ → ℝ → ℝ}
    (slab : ∀ n, ElasticSlab γ (H n) (X n) (A n))
    (eq : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc 0 (H n), t ∈ Icc 0 (H m) →
      X m t = X n t ∧ A m t = A n t)
    (cofinal : ∀ T : ℝ, ∃ n : ℕ, T < H n) :
    ∃ (Y : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ), (∀ T : ℝ, 0 < T → ElasticSlab γ T Y B) ∧
      ∀ n, ∀ t ∈ Icc 0 (H n), Y t = X n t ∧ B t = A n t := by
  choose idx hi using cofinal
  let Y := fun t => X (idx t) t
  let B := fun t => A (idx t) t
  have same (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (H n)) :
      Y t = X n t ∧ B t = A n t := by
    have hn : t ∈ Icc 0 (H (idx t)) := ⟨ht.1, (hi t).le⟩
    rcases le_total n (idx t) with h|h
    · exact eq n (idx t) h t ht hn
    · obtain ⟨e, a⟩ := eq (idx t) n h t hn ht
      exact ⟨e.symm, a.symm⟩
  refine ⟨Y, B, ?_, same⟩
  intro T ht
  exact (slab (idx T)).restrict_eq ht (hi T).le
    (fun t h => same _ t ⟨h.1, h.2.trans (hi T).le⟩)

/-- One evolution for all physical times, retaining the initial spatial
labels, the initial clock, and its spatial tangent formula on the first slab. -/
theorem phase_union {r : ℝ} {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ → ℝ} {γ : ℝ → ℂ}
    (perγ : Function.Periodic γ period) (pos : 0 < r)
    (vel : ∀ x, HasDerivAt γ ((r:ℂ) * direction (θ 0 0 x)) x)
    (hp : ∀ n, 0 < h n) (p : ∀ n, PhasePath (h n) (θ n))
    (eq : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc 0 (h n), θ m t = θ n t)
    (cofinal : ∀ T : ℝ, ∃ n : ℕ, T < runTime r (θ n) (h n)) :
    ∃ X A c, (∀ T : ℝ, 0 < T → ElasticSlab γ T X A) ∧ NativeClock r (h 0) (θ 0) c ∧
      ∀ t ∈ Icc 0 (runTime r (θ 0) (h 0)), ∀ x,
        HasDerivAt (X t) (density (radiusFromPhase r (θ 0)) (θ 0) (c t) x) x := by
  have init (n : ℕ) (x : ℝ) : HasDerivAt γ ((r:ℂ) * direction (θ n 0 x)) x := by
    rw [eq 0 n (Nat.zero_le n) 0 ⟨le_rfl,(hp 0).le⟩]
    exact vel x
  choose c hc slab tangent using fun n => (p n).canonical (hp n) perγ pos (init n)
  let H := fun n => runTime r (θ n) (h n)
  let Y := fun n => mapX γ r (θ n) (c n)
  let B := fun n => mapA r (θ n) (c n)
  have same (n m : ℕ) (hn : n ≤ m) (t : ℝ) (ht : t ∈ Icc 0 (H n)) (hu : t ∈ Icc 0 (H m)) :
      Y m t = Y n t ∧ B m t = B n t :=
    ((p m).overlap pos (eq n m hn) (hc n) (hc m) γ ht hu).2
  obtain ⟨X,A,all,matchAll⟩ := slab_union (H:=H) (X:=Y) (A:=B) slab same cofinal
  refine ⟨X,A,c 0,all,hc 0,?_⟩
  intro t ht x
  rw [(matchAll 0 t ht).1]
  exact tangent 0 t ht x

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.phase_union
