import SolitonClassification.Third.Spectrum

/-! # The third energy and its traversal multiplicity -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

open Real
theorem integrate_periods {g : ℝ → ℝ} {L : ℝ} (a : Continuous g)
    (h : Function.Periodic g L) (n : ℕ) :
    (∫ s in (0:ℝ)..(n:ℝ)*L,g s)=n*(∫ s in (0:ℝ)..L,g s) := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [Nat.cast_succ,add_mul,one_mul,← intervalIntegral.integral_add_adjacent_intervals
      (a.intervalIntegrable 0 (n*L)) (a.intervalIntegrable _ _),
      h.intervalIntegral_add_eq _ 0,zero_add,i,add_mul,one_mul]

theorem cover_action (a : Canonical p) (n : ℕ) :
    action (repeatCode p n)=(n:ℝ)^2*action p := by
  obtain ⟨m,h,rfl⟩ := realizes a.1 a.2.1
  have eq := same_route (resize_cut m.signature (n*m.signature 0))
  rw [action,repeatCode,eq,resize_pos,action,from_anchor h]
  change (n:ℝ)*m.curve.period*(∫ t in (0:ℝ)..(n:ℝ)*m.curve.period,m.curve.k t^2)=
    (n:ℝ)^2*(m.curve.period*(∫ t in (0:ℝ)..m.curve.period,m.curve.k t^2))
  rw [integrate_periods (m.curve.continuous_k.fun_pow 2) (m.curve.periodic_k.comp (fun t => t^2))]
  ring

theorem bottom (u : Canonical p) : 4*π^2≤action p := by
  rcases lt_or_ge (36*π) (action p) with a|a
  · exact (Minimum.separation.trans a).le
  have i := attained_return (p:=p) ⟨u.1,u.2.1⟩
  rw [attained_eq] at i
  rcases Minimum.levels.le ⟨i,a⟩ with e|e
  · exact le_of_eq (Eq.symm e)
  · exact Minimum.separation.le.trans (le_of_eq (Eq.symm e))

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

open Real

theorem first_repeat (u : Canonical p) (v : ¬prime p) :
    16*π^2≤action p ∧ (action p≤16*π^2 →
      ∃ q,prime q ∧ action q=4*π^2 ∧ repeatCode q 2=p) := by
  obtain ⟨q,n,b,l,rfl⟩ := Families.decompose u
  have j : n≠1 := by
    intro e
    subst n
    apply v
    simpa only [repeatCode,resize,Nat.cast_one,one_mul,attach_cut] using b
  have h : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have g := prime_canonical b
  have f := bottom g
  have k : 0<action q := lt_of_lt_of_le (by positivity) f
  have a : 4*action q≤(n:ℝ)^2*action q :=
    mul_le_mul_of_nonneg_right (by nlinarith) k.le
  rw [cover_action g]
  refine ⟨by linarith only [a,f],fun t => ?_⟩
  have x : 4*action q=(n:ℝ)^2*action q := by linarith only [a,f,t]
  have d : (n:ℝ)=2 := by nlinarith [mul_right_cancel₀ k.ne' x]
  have e : n=2 := by exact_mod_cast d
  exact ⟨q,b,by linarith only [a,f,t],by rw [e]⟩

theorem primitive_before_double (u : Canonical p) (b : action p<16*π^2) : prime p :=
  by_contra fun e => b.not_ge (first_repeat u e).1

theorem third_alternative :
    ∃ c : ℝ,36*π<c ∧ IsLeast (attained ∩ Ioi (36*π)) c ∧
      (c=16*π^2 ∨ (c<16*π^2 ∧ (∃ p,prime p ∧ action p=c) ∧
        ∀ p,Canonical p → action p=c → prime p)) := by
  obtain ⟨c,l,b,h⟩ := third_level
  refine ⟨c,l,h,?_⟩
  rcases b.eq_or_lt with e|e
  · exact Or.inl e
  have a : c∈energies c := ⟨le_rfl,h.1.1⟩
  obtain ⟨p,i,w⟩ := (energies_eq c).le a
  have j (p : Signature) (k : Canonical p) (t : action p=c) :=
    primitive_before_double k (lt_of_eq_of_lt t e)
  exact Or.inr ⟨e,⟨p,j p i.1 w,w⟩,j⟩

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

open Real
/-- The third energy is attained. The same positive gap above the
lemniscate works simultaneously for every winding and multiplicity. -/
theorem gap_above_lemniscate :
    ∃ δ : ℝ,0<δ ∧ 36*π+δ≤16*π^2 ∧
      (∃ C,Images.SelfSimilar C ∧ bendingAction C=36*π+δ) ∧
      (∀ C,Images.SelfSimilar C → bendingAction C<36*π+δ →
        bendingAction C=4*π^2 ∨ bendingAction C=36*π) ∧
      (∀ p,Canonical p → action p<36*π+δ → prime p) := by
  obtain ⟨c,a,b,h⟩ := third_level
  refine ⟨c-36*π,sub_pos.mpr a,?_⟩
  rw [add_sub_cancel]
  refine ⟨b,h.1.1,?_,fun _ e t => primitive_before_double e (t.trans_le b)⟩
  intro C i u
  have k : bendingAction C∈attained := ⟨C,i,rfl⟩
  have l : bendingAction C≤36*π := le_of_not_gt fun w => u.not_ge (h.2 ⟨k,w⟩)
  rw [attained_eq] at k
  exact Minimum.levels.le ⟨k,l⟩

end ClosedSimilarity.Third

#print axioms ClosedSimilarity.Third.integrate_periods
#print axioms ClosedSimilarity.Third.cover_action
#print axioms ClosedSimilarity.Third.bottom
#print axioms ClosedSimilarity.Third.first_repeat
#print axioms ClosedSimilarity.Third.primitive_before_double
#print axioms ClosedSimilarity.Third.third_alternative
#print axioms ClosedSimilarity.Third.gap_above_lemniscate
