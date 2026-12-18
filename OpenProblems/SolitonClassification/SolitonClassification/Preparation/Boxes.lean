import SolitonClassification.Preparation.Extension

/-! # Free parameters and local analytic readout -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

open Families (cube)

/-- An injective parametrization by a full open unit cube with local
analytic readout. A dimension-zero box contains exactly one point. -/
def Box (n : ℕ) (A : Set E) :=
  ∃ d≤n,∃ (u : Space d → E) (v : E → Space d),
    LocalMap u (cube d) ∧ LocalMap v A ∧ u '' cube d=A ∧ ∀ x∈cube d,v (u x)=x

theorem cube_open (d : ℕ) : IsOpen (cube d) := by
  have e : cube d=univ.pi (fun _ : Fin d => Ioo (0:ℝ) 1) := by
    ext x;simp [cube,Set.mem_pi]
  rw [e]
  exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

theorem Box.connected (h : Box n A) : IsPreconnected A := by
  obtain ⟨d,_,u,_,a,_,e,_⟩ := h
  rw [←e]
  exact (Families.connected_cube d).image u a.cont

theorem Box.nonempty (h : Box n A) : A.Nonempty := by
  obtain ⟨d,_,u,_,_,_,e,_⟩ := h
  rw [←e]
  exact ⟨_,fun _ => 1/2,fun _ => ⟨by norm_num,by norm_num⟩,rfl⟩

theorem Box.mono {m : ℕ} (h : Box n A) (i : n≤m) : Box m A := by
  obtain ⟨d,k,j⟩ := h
  exact ⟨d,k.trans i,j⟩

theorem point_box (n : ℕ) (x : E) : Box n {x} := by
  refine ⟨0,Nat.zero_le _,fun _ => x,fun _ => 0,LocalMap.const _ _,LocalMap.const _ _,?_,
    fun _ _ => Subsingleton.elim _ _⟩
  have t : (cube 0).Nonempty := ⟨0,fun i => Fin.elim0 i⟩
  exact t.image_const _

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

theorem Box.mapTo (h : Box n A) {v : V → E} (k : LocalMap f A)
    (j : LocalMap v D) (e : f '' A=D) (i : ∀ x∈A,v (f x)=x) : Box n D := by
  obtain ⟨d,r,u,p,a,b,U,K⟩ := h
  have m : MapsTo u (Families.cube d) A := image_subset_iff.mp U.le
  have l : MapsTo v D A := by
    rw [←e];rintro _ ⟨x,hx,rfl⟩;rwa [i x hx]
  refine ⟨d,r,f ∘ u,p ∘ v,k.comp a m,b.comp j l,?_,?_⟩
  · rw [←e,←U,image_image];rfl
  · intro x hx
    rw [Function.comp_apply,Function.comp_apply,i _ (m hx),K _ hx]

theorem Box.join (h : Box n A) (x y : E) (p : x∈A) (q : y∈A) :
    Families.joinIn A x y := by
  obtain ⟨d,_,u,v,a,_,eq,i⟩ := h
  have m : MapsTo u (Families.cube d) A := image_subset_iff.mp eq.le
  have j : InjOn u (Families.cube d) := fun _ b _ c e =>
    (i _ b).symm.trans ((congrArg v e).trans (i _ c))
  obtain ⟨l,b,rfl⟩ := eq.ge p
  obtain ⟨r,c,rfl⟩ := eq.ge q
  by_cases t : l=r
  · exact Or.inl (congrArg _ t)
  refine Or.inr ⟨u ∘ Families.segmentAt l r,?_,?_,?_,?_,?_⟩
  · exact fun _ w => (a.opened (cube_open _) _ (Families.cube_stay b c w)).comp
      (Families.segment_an l r).contDiffAt.analyticAt
  · simp [Families.segmentAt]
  · simp [Families.segmentAt]
  · exact fun _ w => m (Families.cube_stay b c w)
  · exact fun _ w _ z e => Families.segment_inj t
      (j (Families.cube_stay b c w) (Families.cube_stay b c z) e)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

open Families (cube)

def prepend (p : Space n × ℝ) : Space (n+1) := Fin.cons p.2 p.1

theorem prepend_smooth (n : ℕ) : ContDiff ℝ ω (prepend (n:=n)) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa only [prepend,Fin.cons_zero] using
      (contDiff_snd : ContDiff ℝ ω (@Prod.snd (Space n) ℝ))
  | succ i =>
    simp only [prepend,Fin.cons_succ]
    fun_prop

theorem prepend_mem {v : Space n} {t : ℝ} (h : v∈cube n) (k : t∈Ioo (0:ℝ) 1) :
    prepend (v,t)∈cube (n+1) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [prepend] using k
  | succ i => simpa [prepend] using h i

theorem Box.cylinder (h : Box n A) :
    Box (n+1) (A ×ˢ Ioo (0:ℝ) 1) := by
  obtain ⟨d,r,u,p,a,b,U,K⟩ := h
  have m : MapsTo u (cube d) A := image_subset_iff.mp U.le
  let F (q : Space (d+1)) := (u (Fin.tail q),q 0)
  let G (q : E × ℝ) := prepend (p q.1,q.2)
  refine ⟨d+1,Nat.succ_le_succ r,F,G,?_,?_,?_,?_⟩
  · have i : MapsTo (fun q : Space (d+1) => Fin.tail q) (cube (d+1)) (cube d) :=
      fun _ h j => h j.succ
    have c : ContDiff ℝ ω (fun q : Space (d+1) => Fin.tail q) := by
      apply contDiff_pi.mpr;intro i;exact contDiff_apply _ _ _
    exact (a.comp (local_of_smooth c) i).pair (local_of_smooth (contDiff_apply _ _ _))
  · have w : MapsTo Prod.fst (A ×ˢ Ioo (0:ℝ) 1) A := fun _ h => h.1
    exact (local_of_smooth (A:=univ) (prepend_smooth d)).comp
      ((b.comp (local_of_smooth contDiff_fst) w).pair (local_of_smooth contDiff_snd))
      (fun _ _ => mem_univ _)
  · ext z
    constructor
    · rintro ⟨q,k,rfl⟩;exact ⟨m (fun i => k i.succ),k 0⟩
    · rintro ⟨k,j⟩
      obtain ⟨q,e,r⟩ := U.ge k
      exact ⟨_,prepend_mem e j,by simp [F,prepend,r]⟩
  · intro q i
    have k : Fin.tail q∈cube d := fun j => i j.succ
    simp only [G,F,prepend,K _ k,Fin.cons_self_tail]

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.cube_open
#print axioms ClosedSimilarity.Preparation.Box.connected
#print axioms ClosedSimilarity.Preparation.Box.nonempty
#print axioms ClosedSimilarity.Preparation.Box.mono
#print axioms ClosedSimilarity.Preparation.point_box
#print axioms ClosedSimilarity.Preparation.Box.mapTo
#print axioms ClosedSimilarity.Preparation.Box.join
#print axioms ClosedSimilarity.Preparation.prepend_smooth
#print axioms ClosedSimilarity.Preparation.prepend_mem
#print axioms ClosedSimilarity.Preparation.Box.cylinder
