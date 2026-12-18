import SolitonClassification.Families.Catalogue

/-! # Removing multiple traversals by one compact test -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def prime (p : Signature) := Primitive (Shooting.cut p) (p 0)

def resize (p : Signature) (l : ℝ) := attach (Shooting.cut p) l

def repeatCode (p : Signature) (n : ℕ) := resize p (n*p 0)

theorem resize_pos (p : Signature) (l : ℝ) : resize p l 0=l := rfl
theorem resize_cut (p : Signature) (l : ℝ) : Shooting.cut (resize p l)=Shooting.cut p :=
  cut_attach _ _

theorem prime_canonical {p : Signature} (h : prime p) : Canonical p := by
  have z : Canonical (attach (Shooting.cut p) (p 0)) := h.1
  rwa [attach_cut] at z

theorem return_resize {p : Signature} (h : Canonical p) {l : ℝ} (r : 0<l) :
    Canonical (resize p l) ↔ residualSq (resize p l)=0 := by
  rw [repeat_iff (resize_cut p l).symm h,periodic_iff,same_route (resize_cut p l),
    resize_pos,and_iff_right r]

theorem repeat_canonical {p : Signature} (h : prime p) (n : ℕ) (u : 0<n) :
    Canonical (repeatCode p n) := by
  have a := (prime_canonical h).1
  apply (unique_cover h _).mpr
  exact ⟨n,⟨u,rfl⟩,fun m j => Nat.cast_injective (mul_right_cancel₀ a.ne' j.2.symm)⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

theorem middle_multiple {L r : ℝ} (h : 0<r) {n : ℕ}
    (e : L=n*r) (u : 1<n) :
    ∃ m : ℕ,0<m ∧ ∃ t∈Icc (1/3:ℝ) (2/3), L*t=m*r := by
  let m := n/2
  have g : (n:ℝ)≤3*m := by exact_mod_cast (show n≤3*m by unfold m;omega)
  have j : 3*(m:ℝ)≤2*n := by exact_mod_cast (show 3*m≤2*n by unfold m;omega)
  have l : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine ⟨m,by unfold m;omega,m/n,⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ l];linarith only [g]
  · rw [div_le_iff₀ l];linarith only [j]
  · rw [e];field_simp

/-- A shorter primitive period always produces a return in the middle third. -/
theorem middle {p : Signature} (h : Canonical p) :
    prime p ↔ ∀ t∈Icc (1/3:ℝ) (2/3),¬Canonical (resize p (p 0*t)) := by
  constructor
  · intro k t u w
    have q : p 0≤p 0*t := k.2 w
    exact q.not_gt (mul_lt_of_lt_one_right h.1 (by linarith only [u.2]))
  · intro z
    have j : Canonical (attach (Shooting.cut p) (p 0)) := by rwa [attach_cut]
    obtain ⟨r,a,_⟩ := shortest (show Effective (Shooting.cut p) from ⟨_,j⟩)
    have l : 0<r := a.1.1
    obtain ⟨n,⟨v,e⟩,_⟩ := (unique_cover a _).mp j
    by_cases i : n=1
    · have f : p 0=r := by simpa only [i,Nat.cast_one,one_mul] using e
      unfold prime; rwa [f]
    · obtain ⟨m,w,t,u,b⟩ := middle_multiple l e (show 1<n by omega)
      apply (z t u).elim
      apply (unique_cover a _).mpr
      exact ⟨m,⟨w,b⟩,fun k d =>
        Nat.cast_injective (mul_right_cancel₀ l.ne' (d.2.symm.trans b))⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def probe (y : Signature × ℝ) := resize y.1 (y.1 0*y.2)

theorem probe_smooth : ContDiff ℝ ω probe := by
  apply contDiff_pi.mpr;intro i
  fin_cases i <;> simp [probe,resize,attach,Shooting.cut] <;> fun_prop

theorem primitive_test (p : Signature) :
    prime p ↔ Canonical p ∧ Clear (residualSq ∘ probe) (1/3) (2/3) 0 p := by
  by_cases h : Canonical p
  · rw [and_iff_right h,middle h]
    apply forall_congr';intro t
    apply forall_congr';intro u
    exact not_congr (return_resize h (mul_pos h.1 (by linarith only [u.1] : 0<t)))
  · exact iff_of_false (fun z => h (prime_canonical z)) (fun r => h r.1)

theorem prime_tame : Tame {p | prime p} := by
  have g : ContDiff ℝ ω residualSq := contDiff_iff_contDiffAt.mpr
    (fun x => (residual_analytic x (mem_univ _)).contDiffAt)
  have j := Tame.opened (clear_open (g.comp probe_smooth) (1/3) (2/3) 0)
  convert canonical_tame.inter j using 1
  exact Set.ext primitive_test

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def base := {p | prime p}

theorem catalogue_of_subset {s : Set Signature} (t : Tame s)
    (e : ∀ p∈s,Canonical p) : Nonempty (Catalogue 4 s) := by
  have z : interior s=∅ :=
    Set.eq_empty_of_subset_empty ((interior_mono (show s ⊆ {p | Canonical p} from
      fun _ h => e _ h)).trans no_interior.le)
  have r : Module.finrank ℝ Signature=5 := by
    unfold Signature;rw [Module.finrank_pi,Fintype.card_fin]
  exact (Atlas.mono (t.thin z) (m:=4) (by rw [r])).catalogue

theorem primitive_catalogue : Nonempty (Catalogue 4 base) :=
  catalogue_of_subset prime_tame (fun _ p => prime_canonical p)

theorem repeat_injective {p q : Signature} (a : prime p) (b : prime q)
    {m n : ℕ} (i : repeatCode p m=repeatCode q n) : p=q ∧ m=n := by
  have j : Shooting.cut p=Shooting.cut q := by
    simpa only [repeatCode,resize_cut] using congrArg Shooting.cut i
  have l : p 0=q 0 := by
    have d : Primitive (Shooting.cut q) (p 0) := by rw [←j];exact a
    exact IsLeast.unique d b
  have y : p=q := by
    calc
      _ = attach (Shooting.cut p) (p 0) := (attach_cut _).symm
      _ = attach (Shooting.cut q) (q 0) := by rw [j,l]
      _ = _ := attach_cut q
  subst q
  refine ⟨rfl,?_⟩
  have r : (m:ℝ)*p 0=n*p 0 := congrFun i 0
  exact Nat.cast_injective (mul_right_cancel₀ (prime_canonical a).1.ne' r)

theorem decompose {p : Signature} (h : Canonical p) :
    ∃ q n,prime q ∧ (0:ℕ)<n ∧ repeatCode q n=p := by
  have j : Canonical (attach (Shooting.cut p) (p 0)) := by rwa [attach_cut]
  obtain ⟨r,a,_⟩ := shortest (show Effective (Shooting.cut p) from ⟨_,j⟩)
  obtain ⟨n,⟨v,e⟩,_⟩ := (unique_cover a _).mp j
  refine ⟨resize p r,n,?_,v,?_⟩
  · rwa [prime,resize_cut,resize_pos]
  · rw [repeatCode,resize_pos,←e,resize,resize_cut,attach_cut]

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.return_resize
#print axioms ClosedSimilarity.Families.repeat_canonical
#print axioms ClosedSimilarity.Families.middle
#print axioms ClosedSimilarity.Families.primitive_test
#print axioms ClosedSimilarity.Families.prime_tame
#print axioms ClosedSimilarity.Families.primitive_catalogue
#print axioms ClosedSimilarity.Families.repeat_injective
#print axioms ClosedSimilarity.Families.decompose
