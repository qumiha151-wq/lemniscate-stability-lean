import SolitonClassification.Preparation.Limits

/-! # Polynomial representatives for all auxiliary tests -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

/-- An auxiliary analytic function has a polynomial representative
on the zeros of the prepared equation. No regularity of that function
in the last variable is required beyond analyticity. -/
theorem represent_on_roots {u : E → Space (n+1)} (h : u 0=0) (c : AnalyticAt ℝ u 0)
    {f : E × ℝ → ℝ} (k : AnalyticAt ℝ f 0) :
    ∃ Q : E → Polynomial ℝ,Family 0 Q ∧
      ∀ᶠ z in 𝓝 0,evalAt (weier u) z=0 → evalAt Q z=f z := by
  obtain ⟨p,a⟩ := k
  let e : Space (n+1) := basis 0
  obtain ⟨r,j,b,d⟩ := small ((probeAt_small h).eventually (open_good e a.radius_pos))
  let v := value p e ∘ probeAt u r
  have z : AnalyticAt ℝ v 0 := b.comp (probeAt_an c r)
  have m := (probeAt_an c r).continuousAt.eventually d
  refine ⟨entry v r,entry_family z r,?_⟩
  filter_upwards [original a,(continuous_fst.tendsto (0:E × ℝ)).eventually m] with y i l t
  rw [evalAt,entry_eval]
  exact read_value (M:=(probeAt u r y.1).2) (e:=e)
    (by simp [e,on_basis]) (eigen_at j t) l i

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

theorem match_label (j : L≤𝓝 x) (nz : P x≠0) (single : Isolates P x L)
    (k : Selects P Q x L) (c : ∀ t,AnalyticAt ℝ (evalAt Q) (x,t)) (h : (P x).eval t=0) :
    ∀ᶠ z in L ×ˢ 𝓝 t,evalAt P z=0 → ((Q x).eval t=0 ↔ evalAt Q z=0) := by
  by_cases v : (Q x).eval t=0
  · obtain ⟨f,hf,l,r⟩ := k nz t h v
    have m := (single nz t h).match j hf.continuousAt l (r.mono fun _ i => i.1)
    filter_upwards [m,tendsto_fst.eventually r] with z w e b
    exact iff_of_true v (by rw [evalAt,← w b];exact e.2)
  · have o := (c t).continuousAt.eventually_ne (y:=0) v
    rw [nhds_prod_eq] at o
    exact (o.filter_mono (Filter.prod_mono j le_rfl)).mono fun _ i _ => iff_of_false v i

def germRoot (P : E → Polynomial ℝ) (L : Filter E) (t : ℝ) :=
  (L ×ˢ 𝓝 t) ⊓ 𝓟 {z | evalAt P z=0}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem germ_iff {D : E × ℝ → Prop} :
    (∀ᶠ z in germRoot P L t,D z) ↔ ∀ᶠ z in L ×ˢ 𝓝 t,evalAt P z=0 → D z :=
  eventually_inf_principal

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

omit [NormedSpace ℝ E] in
theorem germ_le (j : L≤𝓝 x) :
    germRoot P L t ≤ 𝓝 (x,t) := by
  rw [nhds_prod_eq];exact inf_le_of_left_le (Filter.prod_mono j le_rfl)

theorem test_trace {f : E × ℝ → ℝ}
    (j : L≤𝓝 x) (nz : P x≠0) (i : Isolates P x L)
    (k : Selects P Q x L) (c : ∀ t,AnalyticAt ℝ (evalAt Q) (x,t))
    (d : ∀ᶠ z in 𝓝 (x,t),evalAt P z=0 → evalAt Q z=f z) (h : (P x).eval t=0) :
    Same f (x,t) (germRoot P L t) := by
  have b := match_label j nz i k c h
  have e := d.self_of_nhds h
  apply germ_iff.mpr
  rw [nhds_prod_eq] at d
  filter_upwards [b,d.filter_mono (Filter.prod_mono j le_rfl)] with z m a w
  rw [← e,← a w];exact m w

omit [NormedSpace ℝ E] in
theorem rectangle {D : E × ℝ → Prop} (u : ∀ᶠ z in 𝓝 0,D z) :
    ∃ V∈𝓝 (0:ℝ),∀ᶠ x in 𝓝 (0:E),∀ t∈V,D (x,t) := by
  rw [show (0:E × ℝ)=((0:E),(0:ℝ)) from rfl,nhds_prod_eq] at u
  obtain ⟨A,a,B,b,g⟩ := eventually_prod_iff.mp u
  exact ⟨_,b,a.mono fun _ i _ k => g i k⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {a b : ℝ} {L : Filter E} {g : ℝ → E → ℝ} {R' : E → Set ℝ}

theorem root_tests [FiniteDimensional ℝ E] {u : E → Space (n+1)}
    (h : u 0=0) (a : AnalyticAt ℝ u 0) {D : E × ℝ → Prop} (d : Decides 0 D) :
    ∃ V∈𝓝 (0:ℝ),After 0 (fun x L => ∀ t∈V,(weier u x).eval t=0 →
      Agrees D (x,t) (germRoot (weier u) L t)) := by
  obtain ⟨S,i,w,b⟩ := d
  choose! q c e using fun f r => represent_on_roots h a (w f r)
  have v : ∀ᶠ z in 𝓝 (0:E × ℝ),∀ f∈S,∀ᶠ y in 𝓝 z,
      evalAt (weier u) y=0 → evalAt (q f) y=f y :=
    (eventually_all_finite i).mpr fun f r => (e f r).eventually_nhds
  obtain ⟨V,k,m⟩ := rectangle (b.and v)
  have p := weier_family a
  obtain ⟨_,j⟩ := p.bounded
  have s := after_finite (D:=fun f x L => Selects (weier u) (q f) x L ∧
    ∀ t,AnalyticAt ℝ (evalAt (q f)) (x,t)) i fun f r =>
      (selector p (c f r) j).and (c f r).regular
  refine ⟨V,k,((after_near m).and ((isolate p j).and s)).mono ?_⟩
  rintro x L l ⟨U,I,B⟩ t g z
  apply (U t g).1 _ (germ_le l)
  intro f y
  exact test_trace l (weier_ne _ _) I (B _ y).1 (B _ y).2 ((U t g).2 _ y) z

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.represent_on_roots
#print axioms ClosedSimilarity.Preparation.match_label
#print axioms ClosedSimilarity.Preparation.germ_iff
#print axioms ClosedSimilarity.Preparation.germ_le
#print axioms ClosedSimilarity.Preparation.test_trace
#print axioms ClosedSimilarity.Preparation.rectangle
#print axioms ClosedSimilarity.Preparation.root_tests
