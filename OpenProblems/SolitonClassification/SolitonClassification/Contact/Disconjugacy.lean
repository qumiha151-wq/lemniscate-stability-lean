import SolitonClassification.Contact.Observation

/-! Linear lower Hessenberg systems and the mixed boundary problem. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Chain
open Observation
variable {a b B : ℝ} {n m : ℕ}

abbrev Vector := ℕ → ℝ
abbrev Path := ℝ → Vector
abbrev Field := ℝ → Vector → Vector

def mix (x y : Vector) (c : ℝ) : Vector := fun i => x i-c*y i
def comb (X Y : Path) (c : ℝ) : Path := fun t => mix (X t) (Y t) c

/-- A linear lower Hessenberg system with nonzero superdiagonal.
The rows only access the first n slots. -/
structure Law (n : ℕ) (a b B : ℝ) (F : Field) : Prop where
  nonneg : 0≤B
  lin : ∀ t∈Icc a b, ∀ x y c i, i<n →
    F t (mix x y c) i=F t x i-c*F t y i
  reg : ∀ x i, i<n → ContinuousOn (fun t => F t x i) (Icc a b)
  cap : ∀ t∈Icc a b, ∀ x A, 0≤A → (∀ j<n, |x j|≤A) → ∀ i<n, |F t x i|≤B*A
  next : ∀ t∈Icc a b, ∀ x i, i+1<n → (∀ j ≤ i, x j=0) → (F t x i=0 ↔ x (i+1)=0)

def Sol (n : ℕ) (a b : ℝ) (F : Field) (X : Path) : Prop :=
  ∀ t∈Icc a b, ∀ i<n, HasDerivWithinAt (fun s => X s i) (F t (X t) i) (Icc a b) t

variable {F : Field} {X Y : Path}

theorem Sol.combine (h : Sol n a b F X) (d : Law n a b B F) (g : Sol n a b F Y)
    (c : ℝ) : Sol n a b F (comb X Y c) := by
  intro t ht i hi
  unfold comb
  rw [d.lin t ht _ _ _ i hi]
  exact (h t ht i hi).fun_sub ((g t ht i hi).const_mul _)

theorem Law.null (d : Law n a b B F) : Sol n a b F (fun _ _ => 0) := by
  intro t ht i hi
  have q := d.cap t ht (fun _ => 0) 0 le_rfl (fun _ _ => by simp) i hi
  rw [mul_zero,abs_nonpos_iff] at q
  rw [q]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

/-- If every component of a solution has its own zero, then the
solution vanishes. The zeros need not occur at the same time. -/
theorem Law.mixed (d : Law n a b B F) (k : B*(b-a)<1) (h : Sol n a b F X)
    (r : ∀ i<n, ∃ t∈Icc a b, X t i=0) :
    ∀ t∈Icc a b, ∀ j<n, X t j=0 := by
  intro t ht j hj
  have c (i : ℕ) (hi : i<n) : ContinuousOn (fun s => |X s i|) (Icc a b) :=
    (show ContinuousOn (fun s => X s i) (Icc a b) from
      fun s hs => (h s hs i hi).continuousWithinAt).abs
  choose y e v using (fun i : Fin n =>
    isCompact_Icc.exists_isMaxOn (show (Icc a b).Nonempty from ⟨t,ht⟩) (c i i.isLt))
  obtain ⟨i,_,f⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |X (y i) i|)
    ⟨⟨j,hj⟩,Finset.mem_univ _⟩
  let A := |X (y i) i|
  have p : 0≤A := abs_nonneg _
  have q (s) (hs : s∈Icc a b) (u) (hu : u<n) : |X s u|≤A :=
    (v ⟨u,hu⟩ hs).trans (f ⟨u,hu⟩ (Finset.mem_univ _))
  obtain ⟨x,hx,z⟩ := r i i.isLt
  have u := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => X t i) (f':=fun t => F t (X t) i) (fun t ht => h t ht i i.isLt)
    (fun t ht => by rw [Real.norm_eq_abs];exact d.cap t ht _ A p (q t ht) i i.isLt)
    (convex_Icc a b) hx (e i)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,z,sub_zero] at u
  have m : |y i - x|≤b-a :=
    abs_le.mpr ⟨by linarith only [(e i).1,hx.2],by linarith only [(e i).2,hx.1]⟩
  have g : A≤B*A*(b-a) := u.trans (mul_le_mul_of_nonneg_left m (mul_nonneg d.nonneg p))
  apply abs_nonpos_iff.mp
  apply (q t ht _ hj).trans
  by_contra! a₀
  linarith only [g,mul_lt_mul_of_pos_right k a₀]

end Chain

end

section

namespace Chain
open Observation
variable {a b B : ℝ} {n m : ℕ}
variable {F : Field} {X Y Z P : Path}

open Metric
open scoped NNReal

def pad (x : Fin n → ℝ) : Vector := fun i => if p : i<n then x ⟨i,p⟩ else 0

def matrix (F : Field) (n : ℕ) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => F t (pad x) i

theorem Law.estimate (d : Law n a b B F) {t : ℝ} (ht : t∈Icc a b) (x : Fin n → ℝ) :
    ‖matrix F n t x‖ ≤ B*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg d.nonneg (norm_nonneg x))).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply d.cap t ht (pad x) _ (norm_nonneg x) _ i i.isLt
  intro j hj
  simpa [pad,hj] using norm_le_pi_norm x ⟨j,hj⟩

theorem Law.lipschitz (d : Law n a b B F) {t : ℝ} (ht : t∈Icc a b) :
    LipschitzWith ⟨B,d.nonneg⟩ (matrix F n t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have e : matrix F n t x-matrix F n t y=matrix F n t (x-y) := by
    funext i
    have k : pad (x-y)=mix (pad x) (pad y) 1 := by
      funext j
      by_cases h : j<n <;> simp [pad,mix,h]
    simp only [Pi.sub_apply,matrix,k,d.lin t ht _ _ _ _ i.isLt,one_mul]
  rw [e]
  exact d.estimate ht _

theorem Law.unit (d : Law n a b B F) (u : a≤b) (k : B*(b-a)<1) (m : ℕ) :
    ∃ Y, Sol n a b F Y ∧ ∀ i<n, Y a i=if i=m then 1 else 0 := by
  let t₀ : Icc a b := ⟨a,left_mem_Icc.mpr u⟩
  let x : Fin n → ℝ := fun i => if i.val=m then 1 else 0
  have g : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold x
    split <;> simp
  let R := (1-B*(b-a))⁻¹
  have p : 0≤R := (inv_pos.mpr (sub_pos.mpr k)).le
  have v := d.nonneg
  have hp : IsPicardLindelof (matrix F n) t₀ x ⟨R,p⟩ 0
      ⟨B*(R+1),by positivity⟩ ⟨B,v⟩ := by
    refine ⟨fun _ h => (d.lipschitz h).lipschitzOnWith,?_,?_,?_⟩
    · intro y _
      exact continuousOn_pi.mpr (fun i => d.reg (pad y) _ i.isLt)
    · intro t ht y hy
      apply (d.estimate ht y).trans
      apply mul_le_mul_of_nonneg_left _ v
      have h : ‖y-x‖≤R := by rw [←dist_eq_norm]; exact mem_closedBall.mp hy
      linarith only [norm_sub_norm_le y x,g,h]
    · change B*(R+1)*max (b-a) (a-a) ≤ R-0
      rw [sub_self,max_eq_left (sub_nonneg.mpr u)]
      have r : (1-B*(b-a))*R=1 := mul_inv_cancel₀ (sub_pos.mpr k).ne'
      linarith only [r,k]
  obtain ⟨f,h,e⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨fun s => pad (f s),?_,?_⟩
  · intro t ht i hi
    simpa only [matrix,pad,hi,dif_pos] using (hasDerivWithinAt_pi.mp (e t ht) ⟨i,hi⟩)
  · intro i hi
    change f a=x at h
    simp [h,pad,x,hi]

end Chain

end

end ClosedSimilarity.ShapeMoments.Contact
