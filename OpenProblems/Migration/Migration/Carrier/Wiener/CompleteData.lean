import Migration.Carrier.Wiener.CoupledProduct
import Mathlib.Topology.MetricSpace.Contracting

/-! # Isometric realization of coupled forcing by a closed graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Wiener

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

open Assembly
abbrev Triple (a b : ℝ) := Space (Paths a b) × Space (Paths a b) × Space (Data a b)
namespace Triple
variable {x y : Triple a b}

def slow (N : ℤ) (j : ℕ) (x : Triple a b) :=
  (N:ℂ)⁻¹ • read (weight N) j x.1

def full (N : ℤ) (j : ℕ) (x : Triple a b) := read (weight N) j x.2.1

def current (N : ℤ) (j : ℕ) (x : Triple a b) := read (weight N) j x.2.2

def Valid (N : ℤ) (j : ℕ) (x : Triple a b) :=
  current N j x = incl a b ∘ (full N j x - slow N j x)

def pair (N : ℤ) (j : ℕ) (x : Triple a b) : Pair a b :=
  fun i => if i then view N (full N j x) else view N (slow N j x)

theorem slow_spec (n : 0 < N) (j : ℕ) (x : Triple a b) :
    OrderSum (weight N) j (slow N j x) ∧
      orderNorm (weight N) j (slow N j x) = (N:ℝ)⁻¹ * ‖x.1‖ := by
  obtain ⟨s,h⟩ := read_spec (long_weight N) j x.1
  obtain ⟨u,v⟩ := PhaseLinear.order_ratio (g:=slow N j x) s (fun i =>
    norm_smul (N:ℂ)⁻¹ (read (weight N) j x.1 i))
  rw [h,norm_inv,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at v
  exact ⟨u,v⟩

end Triple

end

/-! ## Closedness and subtraction in the space of compatible data -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

open Assembly
namespace Triple
variable {x y : Triple a b}

theorem read_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℤ) (j : ℕ) :
    Continuous (read (E:=E) (weight N) j) := by
  apply continuous_pi
  intro i
  exact continuous_const.smul (lp.lipschitzWith_one_eval 1 i).continuous

theorem closed (N : ℤ) (j : ℕ) : IsClosed {x : Triple a b | Valid N j x} := by
  have c : Continuous (full (a:=a) (b:=b) N j) :=
    (read_cont N j).comp continuous_snd.fst
  have d : Continuous (slow (a:=a) (b:=b) N j) :=
    ((read_cont N j).comp continuous_fst).const_smul (N:ℂ)⁻¹
  have u : Continuous (current (a:=a) (b:=b) N j) :=
    (read_cont N j).comp continuous_snd.snd
  refine isClosed_eq u (continuous_pi ?_)
  intro i
  exact (incl a b).continuous.comp ((continuous_apply i).comp (c.sub d))

theorem valid_zero (N : ℤ) (j : ℕ) : Valid N j (0 : Triple a b) := by
  funext i
  simp [current,slow,full,Assembly.read]

theorem slow_sub (N : ℤ) (j : ℕ) (x y : Triple a b) :
    slow N j (x-y) = slow N j x - slow N j y := by
  simp only [slow,Prod.fst_sub,read_sub,smul_sub]

theorem full_sub (N : ℤ) (j : ℕ) (x y : Triple a b) :
    full N j (x-y) = full N j x - full N j y :=
  read_sub _ _ _ _

theorem Valid.sub (u : Valid N j x) (v : Valid N j y) : Valid N j (x-y) := by
  unfold Valid at *
  rw [slow_sub,full_sub,sub_sub_sub_comm,show current N j (x-y) =
    current N j x - current N j y from read_sub _ _ _ _,u,v]
  ext1
  simp

theorem pair_sub (n : 0 < N) (j : ℕ) (x y : Triple a b) :
    pair N j (x-y) = pair N j x - pair N j y := by
  funext i
  cases i
  · simp only [pair,Bool.false_eq_true,↓reduceIte,Pi.sub_apply,slow_sub]
    exact view_sub (slow_spec n j x).1 (slow_spec n j y).1
  simp only [pair,↓reduceIte,Pi.sub_apply,full_sub]
  exact view_sub (read_spec (long_weight N) j _).1 (read_spec (long_weight N) j _).1
end Triple

end

/-! ## The coupled strong bound is exactly the ordinary product norm on the graph -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

open Assembly
namespace Triple
variable {x y : Triple a b}

theorem difference_sum (n : 0 < N) (j : ℕ) (x : Triple a b) :
    OrderSum (weight N) j (full N j x - slow N j x) := by
  obtain ⟨y,f⟩ := pack_exists (long_weight N) (slow_spec n j x).1
  rw [← f,full,← read_sub]
  exact (read_spec (long_weight N) j _).1

theorem difference_view (n : 0 < N) (j : ℕ) (x : Triple a b) :
    changeAt (pair N j x) = view N (full N j x - slow N j x) :=
  (view_sub (read_spec (long_weight N) j x.2.1).1 (slow_spec n j x).1).symm

theorem Valid.strong (v : Valid N j x) (n : 0 < N) (h : ‖x‖ ≤ A) :
    Strong N j (pair N j x) A := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at h
  obtain ⟨u,w⟩ := slow_spec n j x
  obtain ⟨r,z⟩ := read_spec (long_weight N) j x.2.1
  apply Coupled.small n
  · exact ⟨_,u,rfl,w.trans_le (mul_le_mul_of_nonneg_left h.1 (by positivity))⟩
  · exact ⟨_,r,rfl,z.trans_le h.2.1⟩
  rw [difference_view n]
  refine ⟨_,difference_sum n j x,rfl,?_⟩
  change orderNorm (weight N) j (incl a b ∘ _) ≤ _
  rw [← v]
  exact (read_spec (long_weight N) j x.2.2).2.trans_le h.2.2

theorem Valid.bound (v : Valid N j x) (n : 0 < N) (h : Strong N j (pair N j x) A) :
    ‖x‖ ≤ A := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  obtain ⟨u,w⟩ := slow_spec n j x
  obtain ⟨r,z⟩ := read_spec (long_weight N) j x.2.1
  have e : orderNorm (weight N) j (slow N j x) ≤ (N:ℝ)⁻¹*A :=
    Bound.read (S:=supScale a b) h.base n u
  have f : orderNorm (weight N) j (full N j x) ≤ A :=
    Bound.read (S:=supScale a b) h.total n r
  rw [w] at e
  refine ⟨le_of_mul_le_mul_left e (by positivity),z.symm.trans_le f,?_⟩
  have m := h.integrate n
  rw [difference_view n] at m
  rw [← (read_spec (long_weight N) j x.2.2).2]
  change orderNorm (weight N) j (current N j x) ≤ _
  rw [v]
  exact m.read n (difference_sum n j x)

end Triple

end

/-! ## Every bounded pair is represented on the closed graph -/

section

open Frequency Evolution LongPeriod CellFourier
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {A B C D : ℝ}

variable {f g : Field a b}

open Assembly
namespace Triple
variable {x y : Triple a b}

theorem slow_onto (n : 0 < N) (s : OrderSum (weight N) j p) :
    ∃ z : Space (Paths a b), (N:ℂ)⁻¹ • Assembly.read (weight N) j z = p := by
  obtain ⟨u,w⟩ := pack_exists (long_weight N) s
  refine ⟨(N:ℂ) • u,?_⟩
  have t : Assembly.read (weight N) j ((N:ℂ) • u) = (N:ℂ) • Assembly.read (weight N) j u := by
    funext i
    simp only [Assembly.read,lp.coeFn_smul,Pi.smul_apply,smul_comm _ (N:ℂ)]
  rw [t,w,inv_smul_smul₀ (by exact_mod_cast n.ne' : (N:ℂ) ≠ 0)]

theorem onto (n : 0 < N) {P : Pair a b} (h : Strong N j P A) :
    ∃ x : Triple a b, Valid N j x ∧ pair N j x = P ∧ ‖x‖ ≤ A := by
  obtain ⟨p,s,r,_⟩ := h.base
  obtain ⟨q,t,u,_⟩ := h.total
  obtain ⟨z,l⟩ := slow_onto n s
  obtain ⟨w,m⟩ := pack_exists (long_weight N) t
  let x : Triple a b := (z,w,0)
  have i := (Assembly.order_map (long_weight N).nn (incl a b) (difference_sum n j x)).1
  obtain ⟨k,v⟩ := pack_exists (long_weight N) i
  let y : Triple a b := (z,w,k)
  have e : Valid N j y := v
  have a : pair N j y = P := by
    funext b
    cases b
    · exact (congrArg (view N) l).trans r
    exact (congrArg (view N) m).trans u
  exact ⟨y,e,a,e.bound n (a.symm ▸ h)⟩

end Triple

end

end Wiener

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Wiener.Triple.slow_spec
#print axioms MigrationGeometry.Carrier.Wiener.Triple.closed
#print axioms MigrationGeometry.Carrier.Wiener.Triple.Valid.sub
#print axioms MigrationGeometry.Carrier.Wiener.Triple.pair_sub
#print axioms MigrationGeometry.Carrier.Wiener.Triple.Valid.strong
#print axioms MigrationGeometry.Carrier.Wiener.Triple.Valid.bound
#print axioms MigrationGeometry.Carrier.Wiener.Triple.onto
