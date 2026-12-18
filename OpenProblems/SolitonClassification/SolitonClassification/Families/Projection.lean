import SolitonClassification.Families.Induction

/-! # Eliminating one simple root -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def up (E : Type) [Zero E] : E × ℝ := (0,1)

/-- A simple zero in the last variable can be read analytically
from the remaining variables. Only the local left inverse is needed. -/
theorem read_zero {h : E × ℝ → ℝ} {x : E × ℝ}
    (b : AnalyticAt ℝ h x) (z : h x=0) (r : fderiv ℝ h x (up E)≠0) :
    ∃ g : E → E × ℝ, AnalyticAt ℝ g x.1 ∧
      (∀ᶠ y in 𝓝 x,h y=0 → g y.1=y) := by
  let a := fderiv ℝ h x
  let w := (a (up E))⁻¹ • up E
  have r1 : a w=1 := by
    unfold w;rw [map_smul,smul_eq_mul];exact inv_mul_cancel₀ r
  obtain ⟨f,A,B,_⟩ := slice_inverse b b.differentiableAt.hasFDerivAt z r1
  let L (y : E) := (y,(0:ℝ))-a (y,0) • w
  have l (y : E × ℝ) : L y.1=y-a y • w := by
    have m : y=(y.1,(0:ℝ))+y.2 • up E := by ext <;> simp [up]
    have j : a y=a (y.1,0)+y.2*a (up E) := by
      simpa only [map_add,map_smul,smul_eq_mul] using congrArg a m
    have e : a (up E) • w=up E := smul_inv_smul₀ r _
    unfold L
    rw [j,add_smul,mul_smul,e]
    conv_rhs => lhs;rw [m]
    abel
  have al : ContDiff ℝ ω L := by unfold L;fun_prop
  rw [←l x] at A
  refine ⟨f ∘ L,A.comp al.contDiffAt.analyticAt,?_⟩
  filter_upwards [B] with y hy u
  rw [Function.comp_apply,l];exact hy u

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Projection past an analytic equation regular in the last variable
preserves a countable union of local equations. No global root choice. -/
theorem Tame.project_zero {s : Set (E × ℝ)} {h : E × ℝ → ℝ} (t : Tame s)
    (b : AnalyticOnNhd ℝ h s) (z : ∀ x∈s,h x=0)
    (r : ∀ x∈s,fderiv ℝ h x (up E)≠0) : Tame (Prod.fst '' s) := by
  have m : Cover (fun w : Set (E × ℝ) => Tame (Prod.fst '' w)) s := by
    apply small_cover
    intro x hx
    obtain ⟨g,a,e⟩ := read_zero (b _ hx) (z _ hx) (r _ hx)
    obtain ⟨V,i,o,l⟩ := _root_.mem_nhds_iff.mp a.eventually_analyticAt
    have A : AnalyticOnNhd ℝ g V := fun _ y => i y
    obtain ⟨W,c,w,y⟩ := _root_.mem_nhds_iff.mp
      (e.and ((continuous_fst.tendsto x).eventually (o.eventually_mem l)))
    refine ⟨W,w,y,Assembly.one ?_⟩
    have j : Prod.fst '' (s ∩ W)={u | u∈V ∧ g u ∈ s ∩ W ∧ (g u).1=u} := by
      ext u
      constructor
      · rintro ⟨q,⟨qs,qw⟩,rfl⟩
        have p := c qw
        exact ⟨p.2,by rw [p.1 (z q qs)];exact ⟨qs,qw⟩,congrArg Prod.fst (p.1 (z q qs))⟩
      · rintro ⟨_,i1,i2⟩;exact ⟨_,i1,i2⟩
    rw [j]
    have l1 := (t.inter (Cut.of_open w).tame).pull o A
    have l2 : Cut {u | u∈V ∧ (g u).1=u} := by
      let n := Module.finrank ℝ E
      let a : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
        ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
      refine ⟨V,fun u => ‖a ((g u).1-u)‖^2,o,?_,?_⟩
      · intro u hu
        have p : ContDiffAt ℝ ω g u := (A u hu).contDiffAt
        exact ((a.contDiff.contDiffAt.comp u (p.fst.sub contDiffAt_id)).norm_sq ℝ).analyticAt
      · intro u;simp [sub_eq_zero]
    convert l1.inter l2.tame using 1
    ext u;simp
  obtain ⟨ι,d,a,p,q,_⟩ := m
  let _ := d
  refine cover_union p ?_
  intro u
  exact ⟨fun ⟨x,a1,b1⟩ => ((q x).mp a1).elim (fun i ui => ⟨i,x,ui,b1⟩),
    fun ⟨i,x,a1,b1⟩ => ⟨x,(q x).mpr ⟨i,a1⟩,b1⟩⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Tame.opened {S : Set E} (h : IsOpen S) : Tame S :=
  (Cut.of_open h).tame

theorem Tame.equation {f : E → ℝ} (h : ContDiff ℝ ω f) :
    Tame {x | f x=0} :=
  Cut.tame ⟨univ,f,isOpen_univ,fun _ _ => h.contDiffAt.analyticAt,by simp⟩

theorem Tame.equal {f g : E → ℝ} (h : ContDiff ℝ ω f) (k : ContDiff ℝ ω g) :
    Tame {x | f x=g x} := by
  simpa only [Pi.sub_apply,sub_eq_zero] using Tame.equation (h.sub k)

theorem Tame.lt {f g : E → ℝ} (h : ContDiff ℝ ω f) (k : ContDiff ℝ ω g) :
    Tame {x | f x<g x} := Tame.opened (isOpen_lt h.continuous k.continuous)

theorem Tame.le {f g : E → ℝ} (h : ContDiff ℝ ω f) (k : ContDiff ℝ ω g) :
    Tame {x | f x≤g x} := by
  have q : {x | f x≤g x} = {x | f x<g x} ∪ {x | f x=g x} := by
    ext x;simp only [mem_union,mem_ofPred_eq,le_iff_lt_or_eq]
  rw [q];exact (Tame.lt h k).union (Tame.equal h k)

theorem Tame.disjunction {ι : Type} [Countable ι] {p : ι → E → Prop}
    (a : ∀ i,Tame {x | p i x}) : Tame {x | ∃ i,p i x} :=
  cover_union a (fun _ => Iff.rfl)

theorem Tame.conjunction {ι : Type} {p : ι → E → Prop}
    {J : Set ι} (h : J.Finite) (a : ∀ i,Tame {x | p i x}) :
    Tame {x | ∀ i∈J,p i x} := by
  induction J,h using Set.Finite.induction_on with
  | empty => simpa using (Tame.opened (isOpen_univ : IsOpen (univ : Set E)))
  | @insert i J _ _ ih =>
    have m : {x | ∀ j∈insert i J,p j x} = {x | p i x} ∩ {x | ∀ j ∈ J,p j x} := by
      ext;simp
    rw [m];exact (a i).inter ih

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The strict branch and the tied branch are kept separately. -/
theorem Tame.lex {f g : E → ℝ} {p : E → Prop} (h : ContDiff ℝ ω f)
    (k : ContDiff ℝ ω g) (l : Tame {x | p x}) :
    Tame {x | f x≤g x ∧ (f x=g x → p x)} := by
  have m : {x | f x≤g x ∧ (f x=g x → p x)} =
      {x | f x<g x} ∪ ({x | f x=g x} ∩ {x | p x}) := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_ofPred_eq]
    rcases lt_trichotomy (f x) (g x) with i|i|i
    · simp [i,i.le,i.ne]
    · simp [i]
    · simp [i.not_ge,i.not_gt,i.ne']
  rw [m]
  exact (Tame.lt h k).union ((Tame.equal h k).inter l)

theorem Tame.precomp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set F}
    (r : Tame s) {p : E → F} (d : ContDiff ℝ ω p) : Tame {x | p x ∈ s} := by
  simpa using r.pull isOpen_univ (g:=p) (fun _ _ => d.contDiffAt.analyticAt)

theorem Tame.and {p q : E → Prop} (a : Tame {x | p x}) (b : Tame {x | q x}) :
    Tame {x | p x ∧ q x} := a.inter b

theorem Tame.or {p q : E → Prop} (a : Tame {x | p x}) (b : Tame {x | q x}) :
    Tame {x | p x ∨ q x} := a.union b

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.read_zero
#print axioms ClosedSimilarity.Families.Tame.project_zero
#print axioms ClosedSimilarity.Families.Tame.conjunction
#print axioms ClosedSimilarity.Families.Tame.le
#print axioms ClosedSimilarity.Families.Tame.lex
#print axioms ClosedSimilarity.Families.Tame.precomp
