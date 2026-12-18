import SolitonClassification.Families.Direction

/-! # Comparison across the four sign choices -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def overtakes (i : Direction) (p : Signature) (t : ℝ) :=
  toLex (Shooting.cut p) ≤ toLex (score i p t)

def matchSign (i : Direction) (p : Signature) :=
  ∃ t∈pool p,overtakes i p t

/-- Four comparisons can be made by finding a witness in each direction.
The witness need not be the winning time. -/
theorem minimum_test {p : Signature} (h : Canonical p) :
    minimum p (Shooting.cut p) ↔ ∀ i, matchSign i p := by
  constructor
  · intro d i
    obtain ⟨q,w,_⟩ := one_winner h i
    obtain ⟨t,v,e⟩ := w.1
    exact ⟨t,v,by rw [overtakes,e];exact d.2 q ⟨i,w⟩⟩
  · intro y
    refine ⟨canonical_option h,?_⟩
    rintro q ⟨i,w⟩
    obtain ⟨t,v,e⟩ := y i
    exact e.trans (lex_from_above (w.2 t v))

theorem match_fixed (i : Direction) {p : Signature} (h : Canonical p)
    (k : equilibrium p) : matchSign i p ↔ overtakes i p 0 := by
  constructor
  · rintro ⟨t,j,l⟩;rwa [j.2 k] at l
  · intro l;refine ⟨0,?_,l⟩
    obtain ⟨m,r,rfl⟩ := ((classification p).mp h).exists
    exact zero_in_pool r.toAnchored

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

theorem cut_smooth : ContDiff ℝ ω Shooting.cut := by
  apply contDiff_pi.mpr
  intro i;fin_cases i <;> simp [Shooting.cut] <;> fun_prop

theorem score_smooth (i : Direction) :
    ContDiff ℝ ω (fun z : Signature × ℝ => score i z.1 z.2) := by
  have r : ContDiff ℝ ω (fun z : Signature × ℝ => route z.1 z.2 .k) :=
    contDiff_pi.mp route_analytic _
  have a := tangent_an
  have b := normal_an
  apply contDiff_pi.mpr
  intro j;fin_cases j <;> simp [score] <;> fun_prop

theorem overtakes_tame (i : Direction) :
    Tame {z : Signature × ℝ | overtakes i z.1 z.2} :=
  tame_toLex (cut_smooth.comp contDiff_fst) (score_smooth i)

theorem overtakes_zero (i : Direction) : Tame {p | overtakes i p 0} :=
  (overtakes_tame i).precomp (p:=fun p => (p,0)) (by fun_prop)

theorem overtakes_scaled (i : Direction) :
    Tame {z : Signature × ℝ | overtakes i z.1 (z.2*z.1 0)} :=
  (overtakes_tame i).precomp (p:=normalized) (by unfold normalized;fun_prop)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

def contact (f : E × ℝ → ℝ) (B : Set (E × ℝ)) (m : ℕ) :=
  {z | z∈B ∧ (∀ j<m+1,vertical f j z=0) ∧ vertical f (m+1) z≠0}

theorem contact_tame [FiniteDimensional ℝ E]
    (b : Tame B) (h : ContDiff ℝ ω f) (m : ℕ) :
    Tame (Prod.fst '' contact f B m) := by
  have o : Tame {y | vertical f (m+1) y≠0} :=
    Tame.opened (isOpen_ne_fun (vertical_smooth h _).continuous continuous_const)
  have t : Tame (contact f B m) := b.inter ((zero_prefix h (m+1)).inter o)
  exact t.project_zero (h:=vertical f m)
    (fun _ _ => (vertical_smooth h _).contDiffAt.analyticAt)
    (fun _ j => j.2.1 _ (Nat.lt_succ_self _)) (fun _ j => j.2.2)

theorem tame_hit [FiniteDimensional ℝ E] {S : Set E} (b : Tame B)
    (h : ContDiff ℝ ω f) (u : Tame S) (nf : ∀ x∈S,¬∀ t,f (x,t)=0) :
    Tame {x | x∈S ∧ ∃ t,(x,t)∈B ∧ f (x,t)=0} := by
  have l : Tame (⋃ n, Prod.fst '' contact f B n) :=
    cover_union (contact_tame b h) (fun _ => mem_iUnion)
  convert u.inter l using 1
  ext y
  constructor
  · rintro ⟨p,t,q,z⟩
    obtain ⟨_,m,k,r⟩ := finite_pass (B:=B) h (nf y p) (t:=t) (fun _ => q) z
    exact ⟨p,mem_iUnion.mpr ⟨m,(y,t),⟨q,k,r⟩,rfl⟩⟩
  · rintro ⟨p,z⟩
    obtain ⟨m,⟨⟨l,t⟩,⟨q,k,_⟩,rfl⟩⟩ := mem_iUnion.mp z
    exact ⟨p,t,q,k 0 (Nat.succ_pos _)⟩

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.minimum_test
#print axioms ClosedSimilarity.Families.match_fixed
#print axioms ClosedSimilarity.Families.score_smooth
#print axioms ClosedSimilarity.Families.overtakes_tame
#print axioms ClosedSimilarity.Families.tame_hit
