import Migration.Carrier.TraceSpace.TimeAtoms

/-! # An algebra of Fourier expansions carrying an independent scale on each term -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

def carrier (N m : ℤ) (x : Paths a b) (y : Cylinder a b) :=
  x y.1 * tone (waveNo N m) y.2

def Graded (N : ℤ) (L R : ℝ) (i : ℕ) (f : Wiener.Field a b) (A : ℝ) :=
  ∃ (ι : Type) (m : ι → ℤ) (w : ι → ℝ) (x : ι → Paths a b) (c : ι → ℝ),
    (∀ t, Atom N L R i (m t) (w t) (x t) (c t)) ∧
    Summable c ∧ (∑' t, c t) ≤ A ∧
    ∀ y, HasSum (fun t => carrier N (m t) (x t) y) (f y)

namespace Graded
variable (p : Graded N L R i f A)

theorem zero (N : ℤ) (L R : ℝ) (i : ℕ) : Graded N L R i (0 : Wiener.Field a b) 0 := by
  refine ⟨Empty,Empty.elim,Empty.elim,Empty.elim,Empty.elim,fun t => t.elim,?_,?_,?_⟩
  · exact (hasSum_fintype _).summable
  · simp
  intro y
  simp

include p
theorem nn : 0 ≤ A := by
  obtain ⟨_,_,_,_,_,h,_,w,_⟩ := p
  exact (tsum_nonneg fun t => (h t).cost).trans w

theorem enlarge (d : A ≤ B) : Graded N L R i f B := by
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := p
  exact ⟨I,m,w,x,c,h,s,e.trans d,v⟩

theorem add (q : Graded N L R i g B) : Graded N L R i (f+g) (A+B) := by
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := p
  obtain ⟨J,n,z,y,d,k,t,u,l⟩ := q
  have a : HasSum (Sum.elim c d) ((∑' i, c i)+(∑' j, d j)) := HasSum.sum s.hasSum t.hasSum
  refine ⟨I ⊕ J,Sum.elim m n,Sum.elim w z,Sum.elim x y,Sum.elim c d,?_,a.summable,
    a.tsum_eq.trans_le (add_le_add e u),?_⟩
  · rintro (i|j)
    · exact h i
    exact k j
  intro o
  exact HasSum.sum (v o) (l o)

end Graded

end

/-! ## Conjugation, scalar multiplication and changing differential order -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

namespace Graded
variable (p : Graded N L R i f A)

include p

theorem conjugate : Graded N L R i (star f) A := by
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := p
  refine ⟨I,fun t => -m t,w,fun t => star (x t),c,fun t => (h t).conjugate,s,e,?_⟩
  intro y
  apply (Complex.conjCLE.toContinuousLinearMap.hasSum (v y)).congr_fun
  intro t
  symm
  change conj (x t y.1 * tone (waveNo N (m t)) y.2) =
    conj (x t y.1) * tone (waveNo N (-m t)) y.2
  simp [tone_conj,waveNo,neg_div]

theorem smul (z : ℂ) : Graded N L R i (z • f) (‖z‖*A) := by
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := p
  have u := s.hasSum.mul_left ‖z‖
  refine ⟨I,m,w,fun t => z • x t,_,fun t => (h t).smul z,u.summable,
    u.tsum_eq.trans_le (mul_le_mul_of_nonneg_left e (norm_nonneg _)),?_⟩
  intro y
  apply ((v y).mul_left z).congr_fun
  intro t
  simp only [carrier,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]

theorem neg : Graded N L R i (-f) A := by simpa using p.smul (-1)

theorem sub (q : Graded N L R i g B) : Graded N L R i (f-g) (A+B) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem raise (r : 0 ≤ R) (l : 0 < L) : Graded N L R (i+1) f (L⁻¹*A) := by
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := p
  have u := s.hasSum.mul_left L⁻¹
  exact ⟨I,m,w,x,_,fun t => (h t).raise r l,u.summable,
    u.tsum_eq.trans_le (mul_le_mul_of_nonneg_left e (by positivity)),v⟩

theorem lift (r : 0 ≤ R) (l : 1 ≤ L) (t : i ≤ j) : Graded N L R j f A := by
  induction t with
  | refl => exact p
  | step _ h =>
    exact (h.raise r (zero_lt_one.trans_le l)).enlarge
      (mul_le_of_le_one_left p.nn (inv_le_one_of_one_le₀ l))
end Graded

end

/-! ## Bilinear estimates without rearranging the interacting frequencies -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

namespace Graded
variable (p : Graded N L R i f A)

theorem cross {m : ι → ℤ} {n : κ → ℤ} {x : ι → Paths a b} {y : κ → Paths a b}
    (s : ∀ z, HasSum (fun t => carrier N (m t) (x t) z) (f z))
    (t : ∀ z, HasSum (fun j => carrier N (n j) (y j) z) (g z)) (z : Cylinder a b) :
    HasSum (fun d : ι × κ => carrier N (m d.1+n d.2) (x d.1*y d.2) z) ((f*g) z) := by
  have h := ((s z).summable.norm.mul_norm (t z).summable.norm).of_norm
  apply ((s z).mul (t z) h).congr_fun
  intro d
  simp only [carrier,ContinuousMap.mul_apply,waveNo_add,tone_add]
  ring

include p
theorem product (r : 0 ≤ R) (q : Graded N L R j g B) :
    Graded N L R (i+j) (f*g) (16*(A*B)) := by
  have b₀ := p.nn
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := p
  obtain ⟨J,n,z,y,d,k,t,u,l⟩ := q
  have u₀ : 0 ≤ d := fun j => (k j).cost
  have a := (s.hasSum.mul t.hasSum (s.mul_of_nonneg t (fun i => (h i).cost) u₀)).mul_left 16
  exact ⟨I × J,fun b => m b.1+n b.2,fun b => max (w b.1) (z b.2)*2,fun b => x b.1*y b.2,
    _,fun b => (h b.1).product r (k b.2),a.summable,a.tsum_eq.trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul e u (tsum_nonneg u₀) b₀) (by norm_num)),cross v l⟩

theorem smooth (r : 0 ≤ R) (q : Cap N 4 g B) :
    Graded N L R i (f*g) (A*B) := by
  have b₀ := p.nn
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := p
  obtain ⟨y,t,rfl,u⟩ := q
  have t₀ : Summable (fun j => LongPeriod.weight N j^4*‖y j‖) := t
  have u₀ : 0 ≤ (fun j => LongPeriod.weight N j^4*‖y j‖) := fun _ => by simp; positivity
  have a := s.hasSum.mul t₀.hasSum (s.mul_of_nonneg t₀ (fun i => (h i).cost) u₀)
  exact ⟨I × ℤ,fun b => m b.1+b.2,fun b => w b.1 * LongPeriod.weight N b.2,
    fun b => x b.1*y b.2,_,fun b => (h b.1).smooth r _ _,a.summable,
    a.tsum_eq.trans_le (mul_le_mul e u (tsum_nonneg u₀) b₀),
    cross (n:=id) (y:=y) v (fun z => value_sum z.1 z.2 t)⟩
end Graded

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.zero
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.add
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.conjugate
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.lift
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.product
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.smooth
