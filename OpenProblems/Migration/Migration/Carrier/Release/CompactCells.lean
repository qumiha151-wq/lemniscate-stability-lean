import Migration.Carrier.CellFourier.WindingSeries

/-! # Uniform two-phase Fourier analysis with general compact parameters -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Frequency Evolution LongPeriod CellFourier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
  {F : P × ℝ × ℝ → ℂ} {p : P} {x y : ℝ} {a b : ℝ} {N : ℤ} {j k : ℕ}

/-- Last coordinates in order are the slow and fast spatial phase. -/
structure Family (K : Set P) (F : P × ℝ × ℝ → ℂ) : Prop where
  regular : ∀ p ∈ K, ∀ y x, ContDiffAt ℝ ∞ F (p,y,x)
  slow : ∀ p ∈ K, ∀ y x, F (p,y+2*π,x) = F (p,y,x)
  fast : ∀ p ∈ K, ∀ y x, F (p,y,x+2*π) = F (p,y,x)

namespace Family

def dy (F : P × ℝ × ℝ → ℂ) (z : P × ℝ × ℝ) := fderiv ℝ F z (0,1,0)
def dx (F : P × ℝ × ℝ → ℂ) (z : P × ℝ × ℝ) := fderiv ℝ F z (0,0,1)

variable (h : Family K F) (u : p ∈ K)
include h u

theorem cont : Continuous (fun z : ℝ × ℝ => F (p,z)) :=
  continuous_iff_continuousAt.mpr fun z =>
    (h.regular p u z.1 z.2).continuousAt.comp (x:=z) (f:=fun z => (p,z))
      (continuousAt_const.prodMk continuousAt_id)

theorem in_fast (y x : ℝ) :
    HasDerivAt (fun s => F (p,y,s)) (dx F (p,y,x)) x := by
  have z := (hasDerivAt_const x p).prodMk
    ((hasDerivAt_const x y).prodMk (hasDerivAt_id' x))
  exact ((h.regular p u y x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x z

theorem in_slow (y x : ℝ) :
    HasDerivAt (fun s => F (p,s,x)) (dy F (p,y,x)) y := by
  have z := (hasDerivAt_const y p).prodMk
    ((hasDerivAt_id' y).prodMk (hasDerivAt_const y x))
  exact ((h.regular p u y x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y z

omit u

theorem dx_family : Family K (dx F) := by
  constructor
  · intro p u y x
    exact ((h.regular p u y x).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  · intro p u y x
    exact (h.in_fast u _ x).unique ((h.in_fast u y x).congr_of_eventuallyEq
      (Eventually.of_forall fun v => h.slow p u y v))
  exact fun p u y => period_of_derivative
    (f:=fun x => F (p,y,x)) (g:=fun x => dx F (p,y,x)) (h.fast p u y) (h.in_fast u y)

theorem dy_family : Family K (dy F) := by
  constructor
  · intro p u y x
    exact ((h.regular p u y x).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  · intro p u y x
    exact period_of_derivative (f:=fun s => F (p,s,x)) (g:=fun s => dy F (p,s,x))
      (fun s => h.slow p u s x) (fun s => h.in_slow u s x) y
  intro p u y x
  exact (h.in_slow u y _).unique ((h.in_slow u y x).congr_of_eventuallyEq
    (Eventually.of_forall fun v => h.fast p u v x))

end Family

end

/-! ## Uniform bounds and Fourier coefficients along the two spatial phases -/

section
open Frequency Evolution LongPeriod CellFourier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
  {F : P × ℝ × ℝ → ℂ} {p : P} {x y : ℝ} {a b : ℝ} {N : ℤ} {j k : ℕ}
namespace Family
variable (h : Family K F) (c : IsCompact K) (u : p ∈ K)

include h c in
theorem bounded : ∃ C, 0 ≤ C ∧ ∀ p ∈ K, ∀ y x, ‖F (p,y,x)‖ ≤ C := by
  have a : ContinuousOn F (K ×ˢ (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π))) :=
    fun z v => (h.regular _ v.1 _ _).continuousAt.continuousWithinAt
  obtain ⟨C,b⟩ := (c.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn a
  refine ⟨max C 0,le_max_right _ _,fun p k y x => ?_⟩
  have r : Function.Periodic (fun s => F (p,s,x)) (2*π) := fun s => h.slow p k s x
  obtain ⟨l,v,m⟩ := r.exists_mem_Ico period_pos y 0
  have s : Function.Periodic (fun t => F (p,l,t)) (2*π) := h.fast p k l
  obtain ⟨z,w,n⟩ := s.exists_mem_Ico period_pos x 0
  rw [zero_add] at v w
  rw [m,n]
  exact (b _ ⟨k,Ico_subset_Icc_self v,Ico_subset_Icc_self w⟩).trans (le_max_left _ _)

def innerCF (F : P × ℝ × ℝ → ℂ) (p : P) (l : ℤ) (y : ℝ) :=
  cf 0 (fun x => F (p,y,x)) l

def double (F : P × ℝ × ℝ → ℂ) (p : P) (m l : ℤ) := cf 0 (innerCF F p l) m

include h u

theorem inner_cont (l : ℤ) : Continuous (innerCF F p l) :=
  cf_continuous (h.cont u) l

theorem inner_period (l : ℤ) : Frequency.Cyclic (innerCF F p l) := by
  intro y
  exact congrArg (fun f => cf 0 f l) (funext fun x => h.slow p u y x)

theorem inner_d (l : ℤ) (y : ℝ) :
    HasDerivAt (innerCF F p l) (innerCF (dy F) p l y) y :=
  cf_parameter (h.cont u) (h.dy_family.cont u) (h.in_slow u) l y

end Family

end

/-! ## Uniform mixed decay on compact parameter sets -/

section
open Frequency Evolution LongPeriod CellFourier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
  {F : P × ℝ × ℝ → ℂ} {p : P} {x y : ℝ} {a b : ℝ} {N : ℤ} {j k : ℕ}
namespace Family
variable (h : Family K F) (c : IsCompact K) (u : p ∈ K)
include h c

theorem inner_decay (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ l a,
      wt l ^ k * ‖innerCF F p l a‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,r,m⟩ := h.bounded c
    refine ⟨C,r,fun z u l a => ?_⟩
    rw [pow_zero,one_mul]
    exact cf_bound (fun x _ => m z u a x) _ _
  | succ k ih =>
    have p := h.dx_family
    obtain ⟨C,r,m⟩ := ih h
    obtain ⟨D,s,n⟩ := ih p
    refine ⟨C+D,add_nonneg r s,fun z u l a => ?_⟩
    rw [pow_succ,mul_assoc,innerCF,weight_step (f:=fun x => F (z,a,x)) (h.fast z u a)
      (h.in_fast u a) (continuous_iff_continuousAt.mpr fun x =>
        (p.in_fast u a x).continuousAt),mul_add]
    exact add_le_add (m z u l a) (n z u l a)

theorem coeff_decay (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ m l,
      wt m ^ j * (wt l ^ k * ‖double F p m l‖) ≤ C := by
  induction j generalizing F with
  | zero =>
    obtain ⟨C,r,m⟩ := inner_decay h c k
    refine ⟨C,r,fun z u i l => ?_⟩
    rw [pow_zero,one_mul,mul_comm,← le_div_iff₀ (pow_pos (wt_pos _) _)]
    exact cf_bound (fun a _ => (le_div_iff₀ (pow_pos (wt_pos _) _)).mpr
      ((mul_comm _ _).trans_le (m z u l a))) _ _
  | succ j ih =>
    have p := h.dy_family
    obtain ⟨C,r,m⟩ := ih h
    obtain ⟨D,s,n⟩ := ih p
    refine ⟨C+D,add_nonneg r s,fun z u i l => ?_⟩
    rw [pow_succ,mul_assoc,mul_left_comm (wt i),double,
      weight_step (h.inner_period u l) (h.inner_d u l) (p.inner_cont u l),mul_add,mul_add]
    exact add_le_add (m z u i l) (n z u i l)

end Family

end

/-! ## Fourier reconstruction on each fiber -/

section
open Frequency Evolution LongPeriod CellFourier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
  {F : P × ℝ × ℝ → ℂ} {p : P} {x y : ℝ} {a b : ℝ} {N : ℤ} {j k : ℕ}
namespace Family
variable (h : Family K F) (c : IsCompact K) (u : p ∈ K)

include h u

theorem fast_value (y x : ℝ) :
    HasSum (fun l => innerCF F p l y * Frequency.mode 0 l x) (F (p,y,x)) := by
  have v : Frequency.Cyclic (fun s => F (p,y,s)) := h.fast p u y
  have w : ContDiff ℝ ∞ (fun s => F (p,y,s)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (h.regular p u y x).comp (f:=fun s => (p,y,s)) x
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  exact CellFourier.recover v w.continuous (smooth_fast v w).summable_norm x

include c in
theorem slow_value (l : ℤ) (y : ℝ) :
    HasSum (fun m => double F p m l * Frequency.mode 0 m y) (innerCF F p l y) := by
  obtain ⟨C,_,d⟩ := h.coeff_decay c 2 0
  have s : Summable (fun m => ‖double F p m l‖) := by
    have r := moment_of_decay (z:=fun m => double F p m l) (C:=C) (k:=0)
      (fun m => by simpa only [pow_zero,one_mul] using d p u m l)
    simpa only [pow_zero,one_mul] using r
  exact CellFourier.recover (h.inner_period u l) (h.inner_cont u l) s y

end Family

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.Family.dx_family
#print axioms MigrationGeometry.Carrier.Release.Family.dy_family
#print axioms MigrationGeometry.Carrier.Release.Family.bounded
#print axioms MigrationGeometry.Carrier.Release.Family.inner_d
#print axioms MigrationGeometry.Carrier.Release.Family.coeff_decay
#print axioms MigrationGeometry.Carrier.Release.Family.slow_value
