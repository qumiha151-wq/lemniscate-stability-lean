import LengthGrowth.Inflections.RobustThree
import LengthGrowth.Inflections.SimpleMirror

/-! # Counting transverse zeros after an arbitrary increasing change of the arc coordinate -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

variable {A B : ℝ} {f g q : ℝ → ℝ}

structure ArcRoots (f : ℝ → ℝ) (A B : ℝ) : Prop where
  count : {x ∈ Icc A B | f x = 0}.ncard = 3
  regular : ∀ x ∈ Icc A B, f x = 0 → x ∈ Ioo A B ∧ deriv f x ≠ 0

theorem Three.arc (h : Three f g A B) (d : ∀ x, HasDerivAt f (g x) x) :
    ArcRoots f A B := by
  obtain ⟨r,s,t,j,k,l,m,p,q,v,w⟩ := h
  constructor
  · rw [Set.ncard_eq_three]
    refine ⟨r,s,t,k.ne,(k.trans l).ne,l.ne,?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun i => (w x i.1).mp i.2,fun e => ?_⟩
    have i : x ∈ Icc A B := by rcases e with rfl|rfl|rfl <;> constructor <;> linarith
    exact ⟨i,(w x i).mpr e⟩
  intro x i e
  rw [(d x).deriv]
  rcases (w x i).mp e with rfl|rfl|rfl
  · exact ⟨⟨j,k.trans (l.trans m)⟩,p.ne'⟩
  · exact ⟨⟨j.trans k,l.trans m⟩,q.ne⟩
  exact ⟨⟨j.trans (k.trans l),m⟩,v.ne'⟩

structure ArcMap (q : ℝ → ℝ) (A B : ℝ) : Prop where
  left : q 0 = A
  right : q 2 = B
  cont : ContinuousOn q (Icc 0 2)
  proper : ∀ x ∈ Ioo (0:ℝ) 2, 0 < deriv q x

theorem ArcRoots.reparam (h : ArcRoots f A B) (a : ArcMap q A B) : ArcRoots (f ∘ q) 0 2 := by
  have t : StrictMonoOn q (Icc 0 2) := strictMonoOn_of_deriv_pos (convex_Icc _ _) a.cont
    (by rw [interior_Icc]; exact a.proper)
  have i : 0 ≤ (2:ℝ) := by norm_num
  have into (x) (j : x ∈ Icc (0:ℝ) 2) : q x ∈ Icc A B := by
    rw [← a.left,← a.right]
    exact ⟨t.monotoneOn (left_mem_Icc.mpr i) j j.1, t.monotoneOn j (right_mem_Icc.mpr i) j.2⟩
  constructor
  · have z : BijOn q {x ∈ Icc 0 2 | (f ∘ q) x = 0} {x ∈ Icc A B | f x = 0} := by
      refine ⟨fun x j => ⟨into _ j.1,j.2⟩,fun _ u _ v => t.injOn u.1 v.1,?_⟩
      rintro y ⟨j,e⟩
      rw [← a.left,← a.right] at j
      obtain ⟨x,k,rfl⟩ := intermediate_value_Icc i a.cont j
      exact ⟨x,⟨k,e⟩,rfl⟩
    exact z.ncard_eq.trans h.count
  intro x j e
  obtain ⟨m,r⟩ := h.regular _ (into _ j) e
  have b : x ∈ Ioo (0:ℝ) 2 := by
    rw [← a.left,← a.right] at m
    exact ⟨t.lt_iff_lt (left_mem_Icc.mpr i) j |>.mp m.1,
      t.lt_iff_lt j (right_mem_Icc.mpr i) |>.mp m.2⟩
  have u := (a.proper x b).ne'
  exact ⟨b,by rw [deriv_comp x (differentiableAt_of_deriv_ne_zero r)
    (differentiableAt_of_deriv_ne_zero u)]; exact mul_ne_zero r u⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Three.arc
#print axioms LengthGrowth.Inflections.ArcRoots.reparam
