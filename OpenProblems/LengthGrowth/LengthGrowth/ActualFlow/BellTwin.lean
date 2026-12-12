import LengthGrowth.ActualFlow.BellBound

/-! Apply the same estimates to a pair of inputs, with a single
relative factor H for differences. H need not be small. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {L A B H U : ℝ} {f g j k : ℝ → ℝ}

structure Twin (N : ℝ → (ℝ → ℝ) → Prop) (H A : ℝ) (f g : ℝ → ℝ) : Prop where
  left : N A f
  right : N A g
  delta : N (A*H) (f-g)

abbrev PairSup (L H A : ℝ) := Twin (PointCap L) H A
abbrev PairSq (L H A : ℝ) := Twin (NormCap L) H A

namespace Twin

theorem up (v : PairSup L H A f g) (hh : 0 ≤ H) (he : A ≤ B) :
    PairSup L H B f g :=
  ⟨v.left.mono he,v.right.mono he,v.delta.mono (mul_le_mul_of_nonneg_right he hh)⟩

theorem up₂ (v : PairSq L H A f g) (hh : 0 ≤ H) (he : A ≤ B) :
    PairSq L H B f g :=
  ⟨v.left.mono he,v.right.mono he,v.delta.mono (mul_le_mul_of_nonneg_right he hh)⟩

theorem flip (v : PairSup L H A f g) : PairSup L H A (-f) (-g) :=
  ⟨v.left.neg,v.right.neg,by rw [show -f - -g = -(f-g) by abel]; exact v.delta.neg⟩

theorem flip₂ (v : PairSq L H A f g) : PairSq L H A (-f) (-g) :=
  ⟨v.left.neg,v.right.neg,by rw [show -f - -g = -(f-g) by abel]; exact v.delta.neg⟩

theorem plus (v : PairSup L H A f g) (w : PairSup L H B j k) :
    PairSup L H (A+B) (f+j) (g+k) :=
  ⟨v.left.add w.left,v.right.add w.right,by
    rw [add_mul,add_sub_add_comm]; exact v.delta.add w.delta⟩

theorem plus₂ (v : PairSq L H A f g) (w : PairSq L H B j k) :
    PairSq L H (A+B) (f+j) (g+k) :=
  ⟨v.left.add w.left,v.right.add w.right,by
    rw [add_mul,add_sub_add_comm]; exact v.delta.add w.delta⟩

theorem times (v : PairSup L H A f g) (w : PairSup L H B j k) :
    PairSup L H (2*A*B) (f*j) (g*k) := by
  have hm : A*B ≤ 2*A*B := by nlinarith [mul_nonneg v.left.nn w.left.nn]
  refine ⟨(v.left.mul w.left).mono hm,(v.right.mul w.right).mono hm,?_⟩
  rw [show 2*A*B*H = (A*H)*B + A*(B*H) by ring,
    show f*j-g*k = (f-g)*j + g*(j-k) by ring]
  exact (v.delta.mul w.left).add (v.right.mul w.delta)

theorem act (v : PairSup L H A f g) (w : PairSq L H B j k) :
    PairSq L H (2*A*B) (f*j) (g*k) := by
  have hm : A*B ≤ 2*A*B := by nlinarith [mul_nonneg v.left.nn w.left.nn]
  refine ⟨(v.left.act w.left).mono hm,(v.right.act w.right).mono hm,?_⟩
  rw [show 2*A*B*H = (A*H)*B + A*(B*H) by ring,
    show f*j-g*k = (f-g)*j + g*(j-k) by ring]
  exact (v.delta.act w.left).add (v.right.act w.delta)

theorem norm (v : PairSup L H A f g) (hL : 0 ≤ L) :
    PairSq L H (A*Real.sqrt L) f g :=
  ⟨v.left.norm hL,v.right.norm hL,by rw [mul_right_comm]; exact v.delta.norm hL⟩

theorem primitive (v : PairSq L H A f g) (w : PairSq L H B j k) :
    PairSup L H (2*A*B) (bellPrim f j) (bellPrim g k) := by
  have hm : A*B ≤ 2*A*B := by nlinarith [mul_nonneg v.left.nn w.left.nn]
  refine ⟨(v.left.prim w.left).mono hm,(v.right.prim w.right).mono hm,?_⟩
  have he : bellPrim f j - bellPrim g k = bellPrim (f-g) j + bellPrim g (j-k) := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,bellPrim]
    rw [← intervalIntegral.integral_sub (f := fun y => f y * j y) (g := fun y => g y * k y)
      ((v.left.cont.mul w.left.cont).intervalIntegrable _ _)
      ((v.right.cont.mul w.right.cont).intervalIntegrable _ _),
      ← intervalIntegral.integral_add (f := fun y => (f y - g y) * j y)
        (g := fun y => g y * (j y - k y)) ((v.delta.cont.mul w.left.cont).intervalIntegrable _ _)
        ((v.right.cont.mul w.delta.cont).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [show 2*A*B*H = (A*H)*B + A*(B*H) by ring,he]
  exact (v.delta.prim w.left).add (v.right.prim w.delta)

theorem number (L : ℝ) (h : 0 ≤ H) (c : ℝ) :
    PairSup L H |c| (fun _ => c) (fun _ => c) := by
  have hv : PointCap L |c| (fun _ => c) := ⟨abs_nonneg _,continuous_const,fun _ _ => le_rfl⟩
  refine ⟨hv,hv,mul_nonneg (abs_nonneg _) h,continuous_const.sub continuous_const,?_⟩
  intro x _
  simp only [Pi.sub_apply,sub_self,abs_zero]
  exact mul_nonneg (abs_nonneg _) h

end Twin

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Twin.primitive
#print axioms LengthGrowth.RotatingFront.Rows.Join.Twin.act
