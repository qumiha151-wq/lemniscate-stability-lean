import SolitonClassification.Preparation.Cutting

/-! # Finite disjoint analytic decomposition on bounded sets -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

def Meets {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (d : ℕ)
    (B : X → Filter X → Prop) (A : Set X) :=
  Box d A ∧ ∀ y∈A,B y (𝓝[A] y)

def Fits {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ) (B : X → Filter X → Prop) (k : X × ℝ) :=
  ∀ J : Set (X × ℝ),J.Finite → Tiles (Meets d B) (region k.1 k.2 J)

theorem neighborhood (ih : ∀ K : Set (Space n),IsCompact K → Adapt n K)
    {B : Space (n+1) → Filter (Space (n+1)) → Prop} (b : After o B) :
    ∃ r>0,Fits (n+1) B (o,r) := by
  obtain ⟨F,i,w,u⟩ := b.restrict
  obtain ⟨v,d,k⟩ := slant_model i w
  obtain ⟨δ,j,s⟩ := eventually_nhds_iff_ball.mp u
  obtain ⟨r,h,p,q⟩ := ((partition_near ih d k).and
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r from eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds j).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨r,p,fun J a => (h J a).mono ?_⟩
  intro A g e
  exact ⟨e.1,fun x t => s _ (ball_subset_ball q.le (g t).1) A t e.2⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

theorem finite_places {K : Set E} {n : ℕ} {B : E → Filter E → Prop}
    (c : IsCompact K) (w : ∀ x∈K,∃ r>0,Fits n B (x,r)) :
    ∃ S : Set (E × ℝ),S.Finite ∧ (∀ k∈S,Fits n B k) ∧
      K ⊆ ⋃ k∈S,ball k.1 k.2 := by
  let F := {k | Fits n B k}
  have d : K ⊆ ⋃ k∈F, ball k.1 k.2 := by
    intro x h
    obtain ⟨r,j,e⟩ := w x h
    exact mem_iUnion₂.mpr ⟨(x,r),e,mem_ball_self j⟩
  obtain ⟨S,k,f,t⟩ := c.elim_finite_subcover_image (c:=fun k : E × ℝ => ball k.1 k.2)
    (fun _ _ => isOpen_ball) d
  exact ⟨S,f,fun _ e => k e,t⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

theorem cover_all {K : Set E} {n : ℕ} {B : E → Filter E → Prop}
    (c : IsCompact K) (w : ∀ x∈K,∃ r>0,Fits n B (x,r)) :
    ∃ U : Set E,K ⊆ U ∧ Tiles (Meets n B) U := by
  obtain ⟨S,f,i,t⟩ := finite_places c w
  let _ := f.to_subtype
  refine ⟨_,t,Tiles.disjointize (a:=fun k : S => ball k.val.1 k.val.2) ?_ ?_⟩
  · intro x
    exact ⟨fun e => by
      obtain ⟨k,a,b⟩ := mem_iUnion₂.mp e
      exact ⟨⟨k,a⟩,b⟩,fun ⟨k,h⟩ => mem_iUnion₂.mpr ⟨k.val,k.2,h⟩⟩
  · intro k J j
    have r := i k.1 k.2 _ (j.image Subtype.val)
    convert r using 1
    ext x
    refine and_congr_right fun _ => ?_
    exact ⟨fun b _ ⟨u,e,h⟩ => h ▸ b u e,fun b u e => b _ ⟨u,e,rfl⟩⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

theorem zero_dim {K : Set (Space 0)} : Adapt 0 K := by
  intro B w
  rcases K.eq_empty_or_nonempty with rfl|⟨o,e⟩
  · exact ⟨_,subset_rfl,Tiles.empty⟩
  have k : K ⊆ {o} := fun _ _ => Subsingleton.elim _ _
  obtain ⟨_,_,_,h⟩ := (w o e).restrict
  refine ⟨{o},k,Tiles.one ⟨point_box _ _,?_⟩⟩
  intro x j
  have a : x=o := j
  subst x
  exact h.self_of_nhds {o} (mem_singleton o) (fun _ _ _ p _ q => by rw [mem_singleton_iff.mp p,mem_singleton_iff.mp q])

/-- Finite disjoint parametrization, simultaneously adapted to any
property locally obtained after finitely many real analytic zero tests. -/
theorem adapted {n : ℕ} (K : Set (Space n)) (c : IsCompact K) : Adapt n K := by
  induction n with
  | zero => exact zero_dim
  | succ n ih =>
    intro B w
    exact cover_all c (fun _ j => neighborhood ih (w _ j))

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

/-- On each test stratum, the predicate is locally constant. -/
def Agrees {X : Type} (D : X → Prop) (x : X) (L : Filter X) :=
  ∀ᶠ y in L,D x ↔ D y

def Decides (o : E) (D : E → Prop) := After o (Agrees D)

/-- The target set may be neither closed nor open. Tests are needed
also at its limit points. -/
theorem bounded_partition {n : ℕ} {S K : Set (Space n)}
    (c : IsCompact K) (i : S ⊆ K) (h : ∀ o∈K,Decides o (·∈S)) :
    Tiles (Box n) S := by
  obtain ⟨U,k,j⟩ := adapted K c _ h
  exact j.select (i.trans k)
    (fun _ _ w => uniform_local w.1.connected w.2) (fun _ _ w => w.1)

theorem partition_closure {n : ℕ} {S : Set (Space n)}
    (b : Bornology.IsBounded S) (h : ∀ o∈closure S,Decides o (·∈S)) :
    Tiles (Box n) S :=
  bounded_partition b.isCompact_closure subset_closure h

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.neighborhood
#print axioms ClosedSimilarity.Preparation.finite_places
#print axioms ClosedSimilarity.Preparation.cover_all
#print axioms ClosedSimilarity.Preparation.zero_dim
#print axioms ClosedSimilarity.Preparation.adapted
#print axioms ClosedSimilarity.Preparation.bounded_partition
#print axioms ClosedSimilarity.Preparation.partition_closure
