import Migration.FourierCenterCharacter

noncomputable section
namespace MigrationGeometry.NormalJacobi.FourierWitness
open scoped BigOperators

def coordinateWeight (z : ℂ) : ℝ := |z.re|+|z.im|

theorem coordinateWeight_nonneg (z : ℂ) : 0≤coordinateWeight z := by
  unfold coordinateWeight
  positivity

theorem coordinateWeight_add (z w : ℂ) : coordinateWeight (z+w)≤coordinateWeight z+coordinateWeight w := by
  unfold coordinateWeight
  simp only [Complex.add_re,Complex.add_im]
  linarith only [abs_add_le z.re w.re,abs_add_le z.im w.im]

theorem coordinateWeight_mul (z w : ℂ) : coordinateWeight (z*w)≤coordinateWeight z*coordinateWeight w := by
  unfold coordinateWeight
  simp only [Complex.mul_re,Complex.mul_im]
  have h:=abs_sub (z.re*w.re) (z.im*w.im)
  have k:=abs_add_le (z.re*w.im) (z.im*w.re)
  simp only [abs_mul] at h k
  linarith only [h,k]

theorem weight_nonneg (f : Poly) : 0≤weight f :=
  Finset.sum_nonneg fun _ _ => coordinateWeight_nonneg _

theorem weight_on (f : Poly) (S : Finset (ℤ×ℤ)) (h : f.coeff.support⊆S) :
    weight f=∑ k∈S,coordinateWeight (f.coeff k) := by
  classical
  apply Finset.sum_subset h
  intro k _ hn
  simp [Finsupp.notMem_support_iff.mp hn]

theorem coefficient_le_weight (f : Poly) (k : ℤ×ℤ) : coordinateWeight (f.coeff k)≤weight f := by
  classical
  by_cases h : k∈f.coeff.support
  · exact Finset.single_le_sum (fun b _=>coordinateWeight_nonneg (f.coeff b)) h
  · simpa [Finsupp.notMem_support_iff.mp h,coordinateWeight] using weight_nonneg f

theorem weight_zero : weight (0:Poly)=0 := by simp [weight]

theorem weight_add (f g : Poly) : weight (f+g)≤weight f+weight g := by
  classical
  let S:=f.coeff.support ∪ g.coeff.support
  have h : (f+g).coeff.support ⊆ S := Finsupp.support_add
  rw [weight_on _ S h,weight_on f S Finset.subset_union_left,weight_on g S Finset.subset_union_right,
    ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _=>coordinateWeight_add (f.coeff k) (g.coeff k)

theorem weight_neg (f : Poly) : weight (-f)=weight f := by
  simp [weight,Finsupp.sum,AddMonoidAlgebra.coeff_neg]

theorem weight_sub (f g : Poly) : weight (f-g)≤weight f+weight g := by
  simpa only [sub_eq_add_neg,weight_neg] using weight_add f (-g)

theorem weight_single (k : ℤ×ℤ) (z : ℂ) : weight (AddMonoidAlgebra.single k z)=coordinateWeight z := by
  unfold weight coordinateWeight
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index]
  simp

theorem weight_C (z : ℂ) : weight (C z)=coordinateWeight z := weight_single 0 z

theorem weight_sum {α : Type*} (S : Finset α) (f : α→Poly) :
    weight (∑ k∈S,f k)≤∑ k∈S,weight (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight_zero]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (weight_add _ _).trans (add_le_add le_rfl ih)

theorem weight_mul (f g : Poly) : weight (f*g)≤weight f*weight g := by
  classical
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  apply (weight_sum _ _).trans
  calc
    _ ≤ ∑ i∈f.coeff.support, ∑ j∈g.coeff.support, coordinateWeight (f.coeff i)*coordinateWeight (g.coeff j) := by
      apply Finset.sum_le_sum
      intro i _
      apply (weight_sum _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [weight_single]
      exact coordinateWeight_mul _ _
    _ = weight f*weight g := by
      simp only [←Finset.mul_sum,←Finset.sum_mul]
      rfl

theorem weight_add_le {f g : Poly} {a b : ℝ} (hf : weight f≤a) (hg : weight g≤b) :
    weight (f+g)≤a+b := (weight_add _ _).trans (add_le_add hf hg)

theorem weight_sub_le {f g : Poly} {a b : ℝ} (hf : weight f≤a) (hg : weight g≤b) :
    weight (f-g)≤a+b := (weight_sub _ _).trans (add_le_add hf hg)

theorem weight_mul_le {f g : Poly} {a b : ℝ} (hf : weight f≤a) (hg : weight g≤b) :
    weight (f*g)≤a*b :=
  (weight_mul _ _).trans (mul_le_mul hf hg (weight_nonneg _) ((weight_nonneg _).trans hf))

theorem weight_real_C (a : ℝ) : weight (C (a:ℂ))=|a| := by simp [weight_C,coordinateWeight]

def realScale (a : ℝ) (f : Poly) := C (a:ℂ)*f

theorem weight_realScale_le (a : ℝ) {f : Poly} {b : ℝ} (h : weight f≤b) :
    weight (realScale a f)≤|a| * b := weight_mul_le (weight_real_C a).le h

end MigrationGeometry.NormalJacobi.FourierWitness

namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness

def signedSize (z : Mode) : ℕ := size z.re z.im

theorem weight_modesPoly (l : List Mode) : weight (modesPoly l)≤((l.map signedSize).sum:ℕ) := by
  induction l with
  | nil => simp [modesPoly,weight_zero]
  | cons z l ih =>
    change weight (z.monomial+modesPoly l)≤_
    apply (weight_add _ _).trans
    simp only [Mode.monomial,weight_single,coordinateWeight,List.map_cons,List.sum_cons,Nat.cast_add]
    apply add_le_add _ ih
    simp [signedSize,size]

theorem weight_centerPoly_signed (s : Spec) (l : List Raw) :
    weight (centerPoly s l)≤(((signedModes s l).map signedSize).sum:ℕ) := weight_modesPoly _

theorem signedSize_sum (s : Spec) (l : List Raw) :
    ((signedModes s l).map signedSize).sum=(counts s l).1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : ((a.signedModes (a.roundedPair s)).map signedSize).sum=
        a.copies*(a.mode s 0).centerSize s.divisor := by
      by_cases ht:a.time=0 <;> by_cases hx:a.space=0 <;>
        simp [Raw.signedModes,Raw.roundedPair,Mode.reflected,signedSize,Raw.copies,
          Raw.mode,Mode.centerSize,size,ht,hx] <;> omega
    change (((a.signedModes (a.roundedPair s) ++ signedModes s l).map signedSize).sum)=_
    rw [List.map_append,List.sum_append,e,ih]
    rfl

theorem centerPoly_weight_of_fits (s : Spec) (l : List Raw) (L n : ℕ) (b : Bound)
    (h : fits s l L b=true) (hb : b.center≤n*L) : weight (centerPoly s l)≤n*(s.grid:ℝ) := by
  have ⟨_,_,hL,hc,_⟩:=of_decide_eq_true (show decide _=true from h)
  have hu : (counts s l).1*L≤n*s.grid*L := by
    rw [hc]
    simpa only [Nat.mul_right_comm n L s.grid] using Nat.mul_le_mul_right s.grid hb
  have he:=Nat.le_of_mul_le_mul_right hu hL
  apply (weight_centerPoly_signed s l).trans
  rw [signedSize_sum]
  exact_mod_cast he

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.weight_mul
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.centerPoly_weight_of_fits
