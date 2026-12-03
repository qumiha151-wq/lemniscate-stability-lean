import Migration.RiccatiFourierForm
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
set_option autoImplicit false
open Finset
namespace MigrationGeometry.NormalJacobi.FourierWitness.Radix

def GaussianValue (z : ℂ) : Prop := ∃ a b : ℤ, z=(a:ℂ)+(b:ℂ)*Complex.I
def Gaussian (f : Poly) : Prop := ∀q, GaussianValue (f.coeff q)

def InBox (q : ℤ×ℤ) (jLo jHi kLo kHi : ℤ) : Prop :=
  jLo≤q.1 ∧ q.1≤jHi ∧ kLo≤q.2 ∧ q.2≤kHi

def Box (f : Poly) (jLo jHi kLo kHi : ℤ) : Prop :=
  ∀ q∈f.coeff.support, InBox q jLo jHi kLo kHi

theorem GaussianValue.zero : GaussianValue 0 := ⟨0,0,by simp⟩

theorem gaussian_zero : Gaussian (0:Poly) := fun _=>GaussianValue.zero
theorem box_zero (a b c d : ℤ) : Box (0:Poly) a b c d := by simp [Box]

theorem gaussian_single (q : ℤ×ℤ) {z : ℂ} (h : GaussianValue z) :
    Gaussian (AddMonoidAlgebra.single q z : Poly) := by
  intro t
  change GaussianValue ((Finsupp.single q z) t)
  rw [Finsupp.single_apply];split_ifs
  · exact h
  · exact GaussianValue.zero

theorem box_single (q : ℤ×ℤ) (z : ℂ) {a b c d : ℤ} (hq : InBox q a b c d) :
    Box (AddMonoidAlgebra.single q z : Poly) a b c d := by
  intro t ht;by_contra outside
  have ne : q≠t := fun eq=>outside (eq ▸ hq)
  have hh:=Finsupp.mem_support_iff.mp ht
  change (Finsupp.single q z) t≠0 at hh
  simp [ne] at hh

theorem gaussian_C {z : ℂ} (hz : GaussianValue z) : Gaussian (C z) :=
  gaussian_single 0 hz

theorem box_C (z : ℂ) : Box (C z) 0 0 0 0 := box_single 0 z (by simp [InBox])
theorem GaussianValue.add {x y : ℂ} (hx : GaussianValue x) (hy : GaussianValue y) :
    GaussianValue (x+y) := by
  rcases hx with ⟨a,b,rfl⟩;rcases hy with ⟨c,d,rfl⟩
  exact ⟨a+c,b+d,by push_cast;ring⟩
theorem GaussianValue.sub {x y : ℂ} (hx : GaussianValue x) (hy : GaussianValue y) :
    GaussianValue (x-y) := by
  rcases hx with ⟨a,b,rfl⟩;rcases hy with ⟨c,d,rfl⟩
  exact ⟨a-c,b-d,by push_cast;ring⟩
theorem GaussianValue.mul {x y : ℂ} (hx : GaussianValue x) (hy : GaussianValue y) :
    GaussianValue (x*y) := by
  rcases hx with ⟨a,b,rfl⟩;rcases hy with ⟨c,d,rfl⟩
  refine ⟨a*c-b*d,a*d+b*c,?_⟩
  push_cast
  linear_combination (b:ℂ)*d*Complex.I_sq

theorem GaussianValue.sum {α : Type*} (s : Finset α) (f : α→ℂ)
    (h : ∀i∈s, GaussianValue (f i)) : GaussianValue (∑i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GaussianValue.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem Gaussian.add {f g : Poly} (hf : Gaussian f) (hg : Gaussian g) : Gaussian (f+g) :=
  fun q=>(hf q).add (hg q)
theorem Gaussian.sub {f g : Poly} (hf : Gaussian f) (hg : Gaussian g) : Gaussian (f-g) :=
  fun q=>(hf q).sub (hg q)
theorem Gaussian.mul {f g : Poly} (hf : Gaussian f) (hg : Gaussian g) : Gaussian (f*g) := by
  classical
  intro q;rw [AddMonoidAlgebra.coeff_mul]
  apply GaussianValue.sum
  intro x _;apply GaussianValue.sum
  intro y _;dsimp only;split_ifs
  · exact (hf x).mul (hg y)
  · exact GaussianValue.zero

theorem Box.mono {f : Poly} {a b c d A B C D : ℤ} (h : Box f a b c d)
    (ha : A≤a) (hb : b≤B) (hc : C≤c) (hd : d≤D) : Box f A B C D := by
  intro q hq;rcases h q hq with ⟨l,r,l',r'⟩
  exact ⟨ha.trans l,r.trans hb,hc.trans l',r'.trans hd⟩

theorem Box.add {f g : Poly} {a b c d : ℤ} (hf : Box f a b c d) (hg : Box g a b c d) :
    Box (f+g) a b c d := by
  intro q hq
  by_cases f0 : q∈f.coeff.support
  · exact hf q f0
  by_cases g0 : q∈g.coeff.support
  · exact hg q g0
  have hne:=Finsupp.mem_support_iff.mp hq
  change f.coeff q+g.coeff q≠0 at hne
  simp [Finsupp.notMem_support_iff.mp f0,Finsupp.notMem_support_iff.mp g0] at hne

theorem Box.sub {f g : Poly} {a b c d : ℤ} (hf : Box f a b c d) (hg : Box g a b c d) :
    Box (f-g) a b c d := by
  intro q hq
  by_cases f0 : q∈f.coeff.support
  · exact hf q f0
  by_cases g0 : q∈g.coeff.support
  · exact hg q g0
  have hne:=Finsupp.mem_support_iff.mp hq
  change f.coeff q-g.coeff q≠0 at hne
  simp [Finsupp.notMem_support_iff.mp f0,Finsupp.notMem_support_iff.mp g0] at hne

theorem Box.mul {f g : Poly} {a b c d A B C D : ℤ} (hf : Box f a b c d) (hg : Box g A B C D) :
    Box (f*g) (a+A) (b+B) (c+C) (d+D) := by
  classical
  intro q hq;by_contra h
  apply Finsupp.mem_support_iff.mp hq
  rw [AddMonoidAlgebra.coeff_mul];apply Finset.sum_eq_zero;intro x hx
  apply Finset.sum_eq_zero;intro y hy
  have ne : x+y≠q := by
    rintro rfl;apply h
    rcases hf x hx with ⟨l,r,k,v⟩;rcases hg y hy with ⟨l',r',k',v'⟩
    exact ⟨add_le_add l l',add_le_add r r',add_le_add k k',add_le_add v v'⟩
  simp [ne]

def code (S shift : ℤ) (q : ℤ×ℤ) : ℕ := (shift+q.1*S+q.2).toNat
def decode (S shift kLo : ℤ) (i : ℕ) : ℤ×ℤ :=
  (((i:ℤ)-shift-kLo)/S,((i:ℤ)-shift-kLo)%S+kLo)

def digitRe (f : Poly) (S shift kLo : ℤ) (i : ℕ) : ℤ :=
  ⌊(f.coeff (decode S shift kLo i)).re⌋
def digitIm (f : Poly) (S shift kLo : ℤ) (i : ℕ) : ℤ :=
  ⌊(f.coeff (decode S shift kLo i)).im⌋

def radixCharacter (B : ℤ) (hB : 0<B) (S : ℤ) : Multiplicative (ℤ×ℤ) →* ℂ where
  toFun q := (B:ℂ)^(q.toAdd.1*S+q.toAdd.2)
  map_one' := by simp
  map_mul' x y := by
    change (B:ℂ)^((x.toAdd.1+y.toAdd.1)*S+(x.toAdd.2+y.toAdd.2))=_
    rw [show (x.toAdd.1+y.toAdd.1)*S+(x.toAdd.2+y.toAdd.2)=
      (x.toAdd.1*S+x.toAdd.2)+(y.toAdd.1*S+y.toAdd.2) by ring,zpow_add₀]
    exact_mod_cast hB.ne'

def radixEval (B : ℤ) (hB : 0<B) (S : ℤ) : Poly →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℤ×ℤ) (radixCharacter B hB S)

@[simp] theorem radixEval_single (B : ℤ) (hB : 0<B) (S : ℤ) (q : ℤ×ℤ) (z : ℂ) :
    radixEval B hB S (AddMonoidAlgebra.single q z)=z*(B:ℂ)^(q.1*S+q.2) := by
  rw [radixEval,AddMonoidAlgebra.lift_single]
  rfl

@[simp] theorem radixEval_C (B : ℤ) (hB : 0<B) (S : ℤ) (z : ℂ) :
    radixEval B hB S (C z)=z := (radixEval B hB S).commutes z

theorem code_decode (S shift kLo : ℤ) (i : ℕ) : code S shift (decode S shift kLo i)=i := by
  have h:=Int.emod_add_ediv_mul ((i:ℤ)-shift-kLo) S
  dsimp only [code,decode]
  rw [show shift+((i:ℤ)-shift-kLo)/S*S+(((i:ℤ)-shift-kLo)%S+kLo)=(i:ℤ) by
    linarith only [h]]
  simp

theorem decode_code {S shift kLo kHi : ℤ} (hS : 0<S) (width : kHi-kLo<S)
    (q : ℤ×ℤ) (kl : kLo≤q.2) (kr : q.2≤kHi) (lo : 0≤shift+q.1*S+q.2) :
    decode S shift kLo (code S shift q)=q := by
  have d0 : 0≤q.2-kLo := by omega
  have d1 : q.2-kLo<S := by omega
  dsimp only [decode,code]
  rw [Int.toNat_of_nonneg lo,show shift+q.1*S+q.2-shift-kLo=(q.2-kLo)+q.1*S by ring,
    Int.add_mul_ediv_right _ _ hS.ne',Int.add_mul_emod_self_right,
    Int.ediv_eq_zero_of_lt d0 d1,Int.emod_eq_of_lt d0 d1]
  simp

structure Fits (f : Poly) (S shift kLo : ℤ) (n : ℕ) : Prop where
  inside : ∀q∈f.coeff.support, 0≤shift+q.1*S+q.2 ∧ shift+q.1*S+q.2<(n:ℤ)
  inverse : ∀q∈f.coeff.support,decode S shift kLo (code S shift q)=q

theorem fits_of_box {f : Poly} {S shift jLo jHi kLo kHi : ℤ} {n : ℕ}
    (box : Box f jLo jHi kLo kHi) (hS : 0<S) (width : kHi-kLo<S)
    (lo : 0≤shift+jLo*S+kLo) (hi : shift+jHi*S+kHi<(n:ℤ)) : Fits f S shift kLo n := by
  have bounds (q) (hq : q∈f.coeff.support) :
      0≤shift+q.1*S+q.2 ∧ shift+q.1*S+q.2<(n:ℤ) := by
    rcases box q hq with ⟨l,r,k,v⟩
    constructor
    · linarith only [lo,k,mul_le_mul_of_nonneg_right l hS.le]
    · linarith only [hi,v,mul_le_mul_of_nonneg_right r hS.le]
  exact ⟨bounds,fun q hq=>decode_code hS width q (box q hq).2.2.1
    (box q hq).2.2.2 (bounds q hq).1⟩

theorem sum_index {M : Type*} [AddCommMonoid M] {f : Poly} {S shift kLo : ℤ} {n : ℕ}
    (h : Fits f S shift kLo n) (v : ℕ→ℤ×ℤ→M)
    (zero : ∀i q, q∉f.coeff.support → v i q=0) :
    (∑ i∈Finset.range n,v i (decode S shift kLo i))=
      ∑q∈f.coeff.support,v (code S shift q) q := by
  classical
  let image:=f.coeff.support.image (code S shift)
  have sub : image⊆Finset.range n := by
    intro i hi
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hi
    have p:=h.inside q hq
    unfold code
    simp only [Finset.mem_range]
    omega
  have inj : Set.InjOn (code S shift) (f.coeff.support:Set (ℤ×ℤ)) := by
    intro q hq r hr eq
    rw [←h.inverse q hq,eq,h.inverse r hr]
  calc
    _ = ∑i∈image,v i (decode S shift kLo i) := by
      symm;apply Finset.sum_subset sub
      intro i _ hi;apply zero;intro hx;apply hi
      exact Finset.mem_image.mpr ⟨_,hx,code_decode S shift kLo i⟩
    _ = _ := by
      rw [show image=f.coeff.support.image (code S shift) from rfl,Finset.sum_image inj]
      exact Finset.sum_congr rfl (fun q hq=>by rw [h.inverse q hq])

theorem gaussian_parts {z : ℂ} (h : GaussianValue z) :
    (⌊z.re⌋:ℝ)=z.re ∧ (⌊z.im⌋:ℝ)=z.im := by
  rcases h with ⟨a,b,rfl⟩
  simp [Complex.mul_re,Complex.mul_im]

theorem weight_eq_digit_sum {f : Poly} (hg : Gaussian f) {S shift kLo : ℤ} {n : ℕ}
    (h : Fits f S shift kLo n) : weight f=
      (((∑i∈Finset.range n,((digitRe f S shift kLo i).natAbs+(digitIm f S shift kLo i).natAbs)):ℕ):ℝ) := by
  let v:=fun (_ : ℕ) (q : ℤ×ℤ)=>|(f.coeff q).re|+|(f.coeff q).im|
  have sum:=sum_index h v (fun i q hq=>by simp [v,Finsupp.notMem_support_iff.mp hq])
  change (∑q∈f.coeff.support,v (code S shift q) q)=_
  rw [←sum,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro i _
  obtain ⟨a,b⟩:=gaussian_parts (hg (decode S shift kLo i))
  dsimp only [v,digitRe,digitIm]
  simp only [Nat.cast_add,Nat.cast_natAbs,Int.cast_abs,a,b]

theorem digit_le_weight {f : Poly} (hg : Gaussian f) {S shift kLo : ℤ} {n i : ℕ}
    (h : Fits f S shift kLo n) (hi : i<n) :
    (((digitRe f S shift kLo i).natAbs+(digitIm f S shift kLo i).natAbs : ℕ):ℝ)≤weight f := by
  rw [weight_eq_digit_sum hg h]
  exact_mod_cast (Finset.single_le_sum
    (f:=fun j=>(digitRe f S shift kLo j).natAbs+(digitIm f S shift kLo j).natAbs)
    (fun j _=>Nat.zero_le _) (Finset.mem_range.mpr hi))

theorem packed_eval {f : Poly} (hg : Gaussian f) {S shift kLo : ℤ} {n : ℕ}
    (h : Fits f S shift kLo n) (B : ℤ) (hB : 0<B) :
    ((∑i∈Finset.range n,digitRe f S shift kLo i*B^i : ℤ):ℂ)+
      ((∑i∈Finset.range n,digitIm f S shift kLo i*B^i : ℤ):ℂ)*Complex.I=
      (B:ℂ)^shift*radixEval B hB S f := by
  let v:=fun (i : ℕ) (q : ℤ×ℤ)=> f.coeff q*(B:ℂ)^i
  have sum:=sum_index h v (fun i q hq=>by simp [v,Finsupp.notMem_support_iff.mp hq])
  have bne : (B:ℂ)≠0 := by exact_mod_cast hB.ne'
  calc
    _ = ∑i∈Finset.range n,v i (decode S shift kLo i) := by
      push_cast
      rw [Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _
      obtain ⟨a,b⟩:=gaussian_parts (hg (decode S shift kLo i))
      have val : (digitRe f S shift kLo i:ℂ)+(digitIm f S shift kLo i:ℂ)*Complex.I=
              f.coeff (decode S shift kLo i) := by
        apply Complex.ext
        · simpa [digitRe,Complex.mul_re] using a
        · simpa [digitIm,Complex.mul_im] using b
      dsimp only [v];rw [←val];ring
    _ = _ := by
      rw [sum,radixEval,AddMonoidAlgebra.lift_apply']
      unfold Finsupp.sum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro q hq
      have p : ((code S shift q:ℕ):ℤ)=shift+q.1*S+q.2 := Int.toNat_of_nonneg (h.inside q hq).1
      dsimp only [v]
      rw [←zpow_natCast,p,show shift+q.1*S+q.2=shift+(q.1*S+q.2) by ring,zpow_add₀ bne]
      change _=(B:ℂ)^shift*(f.coeff q*(B:ℂ)^(q.1*S+q.2))
      ring

end MigrationGeometry.NormalJacobi.FourierWitness.Radix
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.Radix.Gaussian.mul
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.Radix.Box.mul
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.Radix.weight_eq_digit_sum
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.Radix.packed_eval
