import SolitonClassification.Preparation.Conditions

/-! # Constancy of labels on a connected section -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

variable {S : Set (E → Polynomial ℝ)}

theorem Control.label (j : L≤𝓝 x) (u : Control P S a b x L)
    (q : Q∈S) (h : (P x).eval t=0) :
    ∀ᶠ z in L ×ˢ 𝓝 t,evalAt P z=0 → ((Q x).eval t=0 ↔ evalAt Q z=0) := by
  obtain ⟨k,c⟩ := u.test Q q
  by_cases v : (Q x).eval t=0
  · obtain ⟨f,hf,l,r⟩ := k u.nz t h v
    have m := (u.single u.nz t h).match j hf.continuousAt l (r.mono fun _ i => i.1)
    filter_upwards [m,tendsto_fst.eventually r] with z w e b
    exact iff_of_true v (by rw [evalAt,← w b];exact e.2)
  · have o := (c t).continuousAt.eventually_ne (y:=0) v
    rw [nhds_prod_eq] at o
    exact (o.filter_mono (Filter.prod_mono j le_rfl)).mono fun _ i _ => iff_of_false v i

omit [NormedSpace ℝ E] in
theorem project_filter {A : Set E} {B : Set (E × ℝ)}
    (m : MapsTo Prod.fst B A) (z : E × ℝ) :
    𝓝[B] z ≤ 𝓝[A] z.1 ×ˢ 𝓝 z.2 :=
  (continuous_fst.continuousWithinAt.tendsto_nhdsWithin m).prodMk
    continuous_snd.continuousWithinAt

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

variable {S : Set (E → Polynomial ℝ)} {A : Set E} {B : Set (E × ℝ)}

theorem root_label (u : ∀ x∈A,Control P S a b x (𝓝[A] x))
    (m : MapsTo Prod.fst B A) (j : IsPreconnected B)
    (h : ∀ z∈B,evalAt P z=0) (q : Q∈S) :
    UniformOn (Zeros (evalAt Q)) B := by
  apply uniform_local j
  intro z e
  have o := (u z.1 (m e)).label nhdsWithin_le_nhds q (h z e)
  filter_upwards [o.filter_mono (project_filter m z),eventually_mem_nhdsWithin] with w r i
  exact r (h w i)

theorem cell_label (u : ∀ x∈A,Control P S a b x (𝓝[A] x))
    (m : MapsTo Prod.fst B A) (j : IsPreconnected B)
    (h : UniformOn (Zeros (evalAt P)) B) (q : Q∈S)
    (d : ∀ z∈B,evalAt Q z=0 → evalAt P z=0) : UniformOn (Zeros (evalAt Q)) B := by
  by_cases v : ∃ z∈B,evalAt Q z=0
  · obtain ⟨z,e,i⟩ := v
    exact root_label u m j (fun w r => (h _ e _ r).mp (d _ e i)) q
  · push Not at v
    exact fun z e w r => iff_of_false (v z e) (v w r)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

variable {S : Finset (E → Polynomial ℝ)}

/-- One polynomial contains every zero of a finite family. -/
def bundle (S : Finset (E → Polynomial ℝ)) (a b : ℝ) :=
  mark (fun x => ∏ q∈S,q x) a b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem bundle_root (q : Q∈S) (a b : ℝ) {z : E × ℝ}
    (h : evalAt Q z=0) : evalAt (bundle S a b) z=0 := by
  rw [evalAt,bundle,mark,eval_mul,eval_prod,
    Finset.prod_eq_zero_iff.mpr ⟨Q,q,h⟩,mul_zero]

theorem bundle_control [FiniteDimensional ℝ E]
    (p : ∀ q∈S,Family o q) (v : ∀ᶠ x in 𝓝 o,∀ q∈S,q x≠0) (a b : ℝ) :
    After o (Control (bundle S a b) S a b) := by
  refine control S.finite_toSet p ((family_prod p).marked a b) a b
    (by simp [mark]) (by simp [mark]) ?_
  filter_upwards [v] with x h
  exact marked_ne (P:=fun y => ∏ q∈S,q y) (x:=x) (Finset.prod_ne_zero_iff.mpr h) a b

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

variable {S : Finset (E → Polynomial ℝ)} {A : Set E} {B : Set (E × ℝ)}

/-- Given a connected piece of the base, a connected subset of the
cylinder consisting entirely of roots or entirely of nonroots has all
the original zero tests constant. -/
theorem bundle_status (u : ∀ x∈A,Control (bundle S a b) S a b x (𝓝[A] x))
    (m : B ⊆ A ×ˢ Ioo a b) (j : IsPreconnected B)
    (h : UniformOn (fun z : E × ℝ => z.2∈between (bundle S a b) a b z.1) B) :
    ∀ q∈S,UniformOn (Zeros (evalAt q)) B := by
  have e : UniformOn (Zeros (evalAt (bundle S a b))) B := by
    intro z r w k
    simpa only [between,mem_ofPred,Zeros,evalAt,(m r).2,(m k).2,true_and] using h z r w k
  exact fun q w => cell_label u (fun _ t => (m t).1) j e w (fun _ _ => bundle_root w a b)

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Control.label
#print axioms ClosedSimilarity.Preparation.project_filter
#print axioms ClosedSimilarity.Preparation.root_label
#print axioms ClosedSimilarity.Preparation.cell_label
#print axioms ClosedSimilarity.Preparation.bundle_root
#print axioms ClosedSimilarity.Preparation.bundle_control
#print axioms ClosedSimilarity.Preparation.bundle_status
