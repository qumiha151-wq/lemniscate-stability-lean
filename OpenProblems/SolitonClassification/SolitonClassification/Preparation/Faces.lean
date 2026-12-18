import SolitonClassification.Preparation.Coordinates

/-! # Tests for additional boundaries -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

theorem ball_iff (y o : Space (n+1)) (r : ℝ) :
    y∈ball o r ↔ ∀ j,0<y j-(o j-r) ∧ y j-(o j+r)<0 := by
  by_cases p : 0<r
  · rw [mem_ball,dist_pi_lt_iff p]
    refine forall_congr' fun j => ?_
    rw [Real.dist_eq,abs_lt]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  · exact iff_of_false (fun j => p (dist_nonneg.trans_lt (mem_ball.mp j)))
      (fun k => p (by linarith only [(k 0).1,(k 0).2]))

theorem UniformOn.forall {X I : Type} {A : Set X} {D : I → X → Prop}
    (e : ∀ i,UniformOn (D i) A) : UniformOn (fun x => ∀ i,D i x) A :=
  fun _ h _ k => forall_congr' fun _ => e _ _ h _ k

theorem UniformOn.iff {X : Type} {A : Set X} {D G : X → Prop}
    (h : UniformOn D A) (e : ∀ x∈A,G x ↔ D x) : UniformOn G A :=
  fun _ k _ j => (e _ k).trans ((h _ k _ j).trans (e _ j).symm)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

open Polynomial
variable {S H : Finset (Space n → Polynomial ℝ)} {A : Set (Space n × ℝ)}
    {J : Set (Space (n+1) × ℝ)}

def Faces (o v : Space (n+1)) (S : Finset (Space n → Polynomial ℝ))
    (k : Space (n+1) × ℝ) :=
  ∀ j,plane o v j (k.1 j-k.2)∈S ∧ plane o v j (k.1 j+k.2)∈S

theorem Labelled.mono (h : Labelled S A) (k : H ⊆ S) : Labelled H A :=
  fun q e => h q (k e)

theorem Labelled.face (h : Labelled S A) (i : IsPreconnected A)
    {c : Space (n+1)} (e : Faces o v S (c,r)) :
    UniformOn (fun z => slant o v z∈ball c r) A := by
  have k (j : Fin (n+1)) (a : ℝ) :
      ContinuousOn (fun z => slant o v z j-a) A :=
    (((continuous_apply j).comp (slant_smooth o v).continuous).sub continuous_const).continuousOn
  simp only [UniformOn,ball_iff]
  intro x l y m
  apply forall_congr';intro j
  have g := h _ (e j).1
  have d := h _ (e j).2
  rw [plane_value] at g d
  exact and_congr (g.positive i (k j _) _ l _ m) (d.negative i (k j _) _ l _ m)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

open Polynomial
variable {S H : Finset (Space n → Polynomial ℝ)} {A : Set (Space n × ℝ)}
    {J : Set (Space (n+1) × ℝ)}

theorem all_faces (o : Space (n+1)) (d : ∀ j,v j≠0) (h : J.Finite) :
    ∃ H : Finset (Space n → Polynomial ℝ),(∀ k∈J,Faces o v H k) ∧
      ∀ q∈H,(∀ x,Family x q) ∧ ∀ x,q x≠0 := by
  let L (k : Space (n+1) × ℝ) (j : Fin (n+1)) := plane o v j (k.1 j-k.2)
  let U (k : Space (n+1) × ℝ) (j : Fin (n+1)) := plane o v j (k.1 j+k.2)
  have f := h.biUnion (fun k _ => (finite_range (L k)).union (finite_range (U k)))
  refine ⟨f.toFinset,?_,?_⟩
  · intro k e j
    rw [f.mem_toFinset,f.mem_toFinset]
    exact ⟨mem_iUnion₂.mpr ⟨k,e,.inl (mem_range_self j)⟩,
      mem_iUnion₂.mpr ⟨k,e,.inr (mem_range_self j)⟩⟩
  · intro q e
    obtain ⟨k,_,w⟩ := mem_iUnion₂.mp (f.mem_toFinset.mp e)
    rcases w with (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨plane_family _ _ _ _,plane_ne _ (d j) _⟩
    · exact ⟨plane_family _ _ _ _,plane_ne _ (d j) _⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

open Polynomial
variable {S H : Finset (Space n → Polynomial ℝ)} {A : Set (Space n × ℝ)}
    {J : Set (Space (n+1) × ℝ)}

def region {X : Type} [MetricSpace X] (o : X) (r : ℝ) (J : Set (X × ℝ)) :=
  {y | y∈ball o r ∧ ∀ k∈J,y∉ball k.1 k.2}

theorem Labelled.inside (h : Labelled S A) (i : IsPreconnected A)
    (d : ∀ k∈insert (o,r) J,Faces o v S k) :
    UniformOn (fun z => slant o v z∈region o r J) A := by
  intro x a y b
  have u := h.face i (d (o,r) (mem_insert _ _)) _ a _ b
  refine and_congr u (forall_congr' fun k => forall_congr' fun j => ?_)
  exact not_congr (h.face i (d k (mem_insert_of_mem _ j)) _ a _ b)

theorem Faces.mono {k : Space (n+1) × ℝ} (f : Faces o v S k) (h : S ⊆ H) :
    Faces o v H k :=
  fun j => ⟨h (f j).1,h (f j).2⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.ball_iff
#print axioms ClosedSimilarity.Preparation.UniformOn.forall
#print axioms ClosedSimilarity.Preparation.UniformOn.iff
#print axioms ClosedSimilarity.Preparation.Labelled.mono
#print axioms ClosedSimilarity.Preparation.Labelled.face
#print axioms ClosedSimilarity.Preparation.all_faces
#print axioms ClosedSimilarity.Preparation.Labelled.inside
#print axioms ClosedSimilarity.Preparation.Faces.mono
