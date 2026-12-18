import SolitonClassification.Preparation.Restriction

/-! # Persistence and exclusion of witnesses -/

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

variable {D : E × ℝ → Prop} {f : E × ℝ → ℝ} {L : Filter E}

/-- At a point of the fibre a witness persists, or a neighbourhood
excludes all witnesses. This asymmetric statement suffices for projection. -/
def Handles (D : E × ℝ → Prop) (x : E) (L : Filter E) (t : ℝ) :=
  (D (x,t) → ∀ᶠ y in L,∃ s,D (y,s)) ∧ (¬D (x,t) → ∀ᶠ z in L ×ˢ 𝓝 t,¬ D z)

def meetsRoot (f : E × ℝ → ℝ) (D : E × ℝ → Prop) (z : E × ℝ) := f z=0 ∧ D z

theorem rooted (j : L≤𝓝 x) (v : ∀ᶠ z in 𝓝 (x,t),f z=0 ↔ evalAt P z=0)
    (reg : ContinuousAt f (x,t)) (n : P x≠0) (k : Selects P P x L)
    (u : (P x).eval t=0 → Agrees D (x,t) (germRoot P L t)) :
    Handles (meetsRoot f D) x L t := by
  have e := v.self_of_nhds
  rw [nhds_prod_eq] at v
  have m := v.filter_mono (Filter.prod_mono j (le_refl _))
  constructor
  · rintro ⟨a,b⟩
    have h := e.mp a
    obtain ⟨g,c,r,w⟩ := k n t h h
    have l : Tendsto (fun y => (y,g y)) L (L ×ˢ 𝓝 t) :=
      tendsto_id.prodMk ((r ▸ c.continuousAt.tendsto).mono_left j)
    filter_upwards [l.eventually m,l.eventually (germ_iff.mp (u h)),w] with y i q a
    exact ⟨_,(i.mpr a.1),(q a.1).mp b⟩
  · intro a
    by_cases h : f (x,t)=0
    · filter_upwards [m,germ_iff.mp (u (e.mp h))] with z r b d
      exact a ⟨h,(b (r.mp d.1)).mpr d.2⟩
    · have a_clear := reg.eventually_ne h
      rw [nhds_prod_eq] at a_clear
      exact (a_clear.filter_mono (Filter.prod_mono j le_rfl)).mono fun _ l r => l r.1

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {D : E × ℝ → Prop} {f : E × ℝ → ℝ} {L : Filter E}

theorem prepared_handles [FiniteDimensional ℝ E] (c : AnalyticAt ℝ f 0)
    (p : Prepared f (n+1)) (d : Decides 0 D) :
    ∃ V∈𝓝 (0:ℝ),After 0 (fun x L => ∀ t∈V,Handles (meetsRoot f D) x L t) := by
  obtain ⟨u,g,a,h,b,m,v⟩ := p
  have e : ∀ᶠ z in 𝓝 (0:E × ℝ),f z=0 ↔ evalAt (weier u) z=0 := by
    filter_upwards [v,b.continuousAt.eventually_ne m] with z r w
    rw [r,mul_eq_zero,or_iff_left w,evalAt,weier_eval]
  obtain ⟨V,i,j⟩ := rectangle (c.eventually_analyticAt.and e.eventually_nhds)
  obtain ⟨U,k,l⟩ := root_tests h a d
  have y := weier_family a
  obtain ⟨_,s⟩ := y.bounded
  refine ⟨V ∩ U,inter_mem i k,((after_near j).and ((selector y y s).and l)).mono ?_⟩
  rintro x L r ⟨A,B,C⟩ t ⟨u1,u2⟩
  exact rooted r (A t u1).2 (A t u1).1.continuousAt (weier_ne _ _) B (C t u2)

theorem zero_handles [FiniteDimensional ℝ E] (c : AnalyticAt ℝ f 0)
    (p : ¬∀ᶠ t in 𝓝 (0:ℝ),f (0,t)=0) (d : Decides 0 D) :
    ∃ V∈𝓝 (0:ℝ),After 0 (fun x L => ∀ t∈V,Handles (meetsRoot f D) x L t) := by
  by_cases b : f 0=0
  · obtain ⟨m,k,r⟩ := preparation c b p
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
    exact prepared_handles c r d
  · obtain ⟨V,i,j⟩ := rectangle (c.continuousAt.eventually_ne b).eventually_nhds
    refine ⟨V,i,(after_near j).mono ?_⟩
    intro x L r h t e
    have z := h t e
    refine ⟨fun a => (z.self_of_nhds a.1).elim,fun _ => ?_⟩
    rw [nhds_prod_eq] at z
    exact (z.filter_mono (Filter.prod_mono r le_rfl)).mono fun _ l a => l a.1

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {D : E × ℝ → Prop} {f : E × ℝ → ℝ} {L : Filter E}

omit [NormedSpace ℝ E] in
theorem Handles.shift {b : ℝ} (u : Handles (fun z => D ((o,b)+z))
    (x-o) (Filter.map (fun y => y-o) L) (t-b)) : Handles D x L t := by
  have e : (o,b)+(x-o,t-b)=(x,t) := Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
  constructor
  · intro a
    have k := u.1 (by simp only [e];exact a)
    rw [eventually_map] at k
    filter_upwards [k] with y r
    obtain ⟨s,f⟩ := r
    change D (o+(y-o),b+s) at f
    rw [add_sub_cancel] at f;exact ⟨_,f⟩
  · intro a
    have k := u.2 (by simp only [e];exact a)
    have h : Tendsto (fun z : E × ℝ => (z.1-o,z.2-b)) (L ×ˢ 𝓝 t)
        (Filter.map (fun y => y-o) L ×ˢ 𝓝 (t-b)) :=
      (tendsto_map.comp tendsto_fst).prodMk
        ((continuous_id.sub continuous_const).continuousAt.tendsto.comp tendsto_snd)
    filter_upwards [h.eventually k] with z j
    convert j using 2
    exact Prod.ext (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R : E → Polynomial ℝ} {x o : E} {t : ℝ} {m n : ℕ}

variable {D : E × ℝ → Prop} {f : E × ℝ → ℝ} {L : Filter E}

theorem nonflat_translate {b : ℝ} (c : ContDiff ℝ ω f) (h : ¬∀ t,f (o,t)=0) :
    ¬∀ᶠ t in 𝓝 (0:ℝ),f ((o,b)+((0:E),t))=0 := by
  intro a
  let p := fun t : ℝ => f (o,t)
  have w : AnalyticOnNhd ℝ p univ := fun _ _ =>
    (c.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.analyticAt
  have u : Tendsto (fun t => t-b) (𝓝 b) (𝓝 0) := by
    simpa using (show Continuous (fun t => t-b) from by fun_prop).tendsto b
  have e : p =ᶠ[𝓝 b] fun _ => 0 := by
    filter_upwards [u.eventually a] with t ht
    change f (o+0,b+(t-b))=0 at ht
    rwa [add_zero,add_sub_cancel] at ht
  exact h fun t => w.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ b) e (mem_univ t)

theorem local_handles [FiniteDimensional ℝ E] {b : ℝ}
    (c : ContDiff ℝ ω f) (p : ¬∀ t,f (o,t)=0) (d : Decides (o,b) D) :
    ∃ V∈𝓝 b,After o (fun x L => ∀ t∈V,Handles (meetsRoot f D) x L t) := by
  have k : Decides 0 (fun z => D ((o,b)+z)) :=
    Decides.precomp (f:=fun z => (o,b)+z) (x:=0)
      (by simpa using d) (by fun_prop)
  obtain ⟨U,i,j⟩ := zero_handles (analytic_translate
    (show AnalyticAt ℝ f (o,b) from c.contDiffAt.analyticAt)) (nonflat_translate c p) k
  have h := j.at_map (f:=fun y => y-o) (x:=o) (by fun_prop) (sub_self _)
  have u : Tendsto (fun t => t-b) (𝓝 b) (𝓝 0) := by
    simpa using (show Continuous (fun t => t-b) from by fun_prop).tendsto b
  exact ⟨_,u i,h.mono fun x L _ a t v => Handles.shift (b:=b) (a _ v)⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.rooted
#print axioms ClosedSimilarity.Preparation.prepared_handles
#print axioms ClosedSimilarity.Preparation.zero_handles
#print axioms ClosedSimilarity.Preparation.Handles.shift
#print axioms ClosedSimilarity.Preparation.local_handles
