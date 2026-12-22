import Migration.Carrier.CellFourier.UniformPaths

/-! # Uniform Fourier expansions on a physical winding of the two-variable cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

variable (h : Coefficient J δ F) (c : IsCompact J) (v : e ∈ Icc (-δ) δ) (b : e ≠ 0)
  (u : t ∈ J)

theorem recover {f : ℝ → ℂ} (p : Frequency.Cyclic f) (c : Continuous f)
    (s : Summable fun n => ‖cf 0 f n‖) (x : ℝ) :
    HasSum (fun n => cf 0 f n * Frequency.mode 0 n x) (f x) := by
  have r := unique_cf (cyclic_zero.mpr (MovingFrame.absolute_cycle s))
    (MovingFrame.absolute_cont s) (cyclic_zero.mpr p) c (congrFun (MovingFrame.absolute_cf s))
  exact (congrFun r x) ▸ MovingFrame.absolute_series s x

include h v b u

theorem fast_recover (a x : ℝ) :
    HasSum (fun l => inner F e t l a * Frequency.mode 0 l x) (F (e,x,t,a)) := by
  have p := h.fast e v b t u a
  have s : ContDiff ℝ ∞ (fun y => F (e,y,t,a)) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (h.smooth (e,y,t,a) ⟨v,u⟩).comp y (f:=fun z => (e,z,t,a)) (by fun_prop)
  exact recover p s.continuous (smooth_fast p s).summable_norm x

include c in
theorem slow_recover (l : ℤ) (a : ℝ) :
    HasSum (fun m => coeff F e t m l * Frequency.mode 0 m a) (inner F e t l a) := by
  obtain ⟨C,_,d⟩ := coeff_decay h c 2 0
  have s : Summable (fun m => ‖coeff F e t m l‖) := by
    have r := moment_of_decay (z:=fun m => coeff F e t m l) (C:=C) (k:=0)
      (fun m => by simpa only [pow_zero,one_mul] using d e v b t u m l)
    simpa only [pow_zero,one_mul] using r
  exact recover (inner_period h v b u l) (inner_cont h v u l) s a

end

/-! ## Evaluating absolutely convergent double series in physical time -/

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

open LongPeriod
variable {A B a₀ b₀ σ : ℝ} {N : ℤ} (h : Coefficient (Icc A B) δ F)
  (v : e ∈ Icc (-δ) δ) (u : e ≠ 0) (g : Clock A B a₀ b₀ σ)

variable {z : ℤ → ℤ → Paths a₀ b₀} (τ : Icc a₀ b₀) (x : ℝ)

def term (z : ℤ → ℤ → Paths a₀ b₀) (τ : Icc a₀ b₀) (a x : ℝ) (p : ℤ × ℤ) :=
  z p.1 p.2 τ * Frequency.mode 0 p.1 a * Frequency.mode 0 p.2 x

theorem term_sum (s : Mixed wt j wt k z) (a : ℝ) :
    Summable (term z τ a x) := by
  apply Summable.of_norm_bounded (s.absolute wt_one wt_one)
  intro p
  rw [term,norm_mul,norm_mul,mode_norm,mode_norm,mul_one,mul_one]
  exact ContinuousMap.norm_coe_le_norm _ _

include u in
theorem recover_double (s : Mixed wt j wt k (paths h v g)) (a : ℝ) :
    HasSum (term (paths h v g) τ a x) (F (e,x,σ*τ,a)) := by
  have y := term_sum τ x s a
  have z (l) := (slow_recover h isCompact_Icc v u (g.range _ τ.property) l a).mul_right
    (Frequency.mode 0 l x)
  have w := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr y.hasSum
  have r := w.prod_fiberwise (g:=fun l => inner F e (σ*τ) l a * Frequency.mode 0 l x) z
  exact (r.unique (fast_recover h v u (g.range _ τ.property) a x)) ▸ y.hasSum

end

/-! ## Evaluation on the winding line after summing all coincident frequencies -/

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

open LongPeriod
variable {A B a₀ b₀ σ : ℝ} {N : ℤ} (h : Coefficient (Icc A B) δ F)
  (v : e ∈ Icc (-δ) δ) (u : e ≠ 0) (g : Clock A B a₀ b₀ σ)

variable {z : ℤ → ℤ → Paths a₀ b₀} (τ : Icc a₀ b₀) (x : ℝ)

def Represents (N : ℤ) (z : ℤ → Paths a₀ b₀) (f : ℝ → ℝ → ℂ) :=
  ∀ τ : Icc a₀ b₀, ∀ x, HasSum (fun q => z q τ * tone (waveNo N q) x) (f τ x)

theorem tone_scaled (N m : ℤ) (x : ℝ) :
    tone (waveNo N m) x = Frequency.mode 0 m ((N:ℝ)⁻¹ * x) := by
  simp only [tone,waveNo,Frequency.mode,add_zero,div_eq_mul_inv,mul_assoc]

theorem tone_join (p : 0 < N) (q l : ℤ) (x : ℝ) :
    tone (waveNo N q) x = Frequency.mode 0 (slow N 0 q l) ((N:ℝ)⁻¹*x) * Frequency.mode 0 l x := by
  rw [physical_slow p 0 q l,show waveNo N 0 = 0 by simp [waveNo],zero_add,add_comm,
    tone_add,tone_scaled N]
  simp only [Frequency.mode,add_zero]

theorem recover_fold (p : 0 < N) (s : Mixed wt j wt k z) {Y : ℂ}
    (w : HasSum (term z τ ((N:ℝ)⁻¹*x) x) Y) :
    HasSum (fun q => fold N 0 z q τ * tone (waveNo N q) x) Y := by
  apply ((reindex N 0).symm.hasSum_iff.mpr w).prod_fiberwise
  intro q
  have e := (ContinuousMap.evalCLM ℂ τ).hasSum (fold_sum N 0 s q)
  apply (e.mul_right (tone (waveNo N q) x)).congr_fun
  intro l
  rw [tone_join p q l,← mul_assoc]
  rfl

def alongLine (F : CellPoint → ℂ) (e σ : ℝ) (N : ℤ) (τ x : ℝ) :=
  F (e,x,σ*τ,(N:ℝ)⁻¹*x)

include u in
theorem physical_value (p : 0 < N) :
    Represents N (fold N 0 (paths h v g)) (alongLine F e σ N) := by
  obtain ⟨_,_,w⟩ := path_moment h 0 0
  have s := (w v u g).1
  intro τ x
  exact recover_fold τ x p s (recover_double h v u g τ x s _)

end

/-! ## Smooth cell coefficients yield uniformly bounded physical series -/

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

open LongPeriod
variable {A B a₀ b₀ σ : ℝ} {N : ℤ} (h : Coefficient (Icc A B) δ F)
  (v : e ∈ Icc (-δ) δ) (u : e ≠ 0) (g : Clock A B a₀ b₀ σ)

structure Expansion (N : ℤ) (j : ℕ) (z : ℤ → Paths a₀ b₀) (f : ℝ → ℝ → ℂ)
    (C : ℝ) : Prop where
  sum : OrderSum (weight N) j z
  bound : orderNorm (weight N) j z ≤ C
  value : Represents N z f

def Uniform (A B δ : ℝ) (F : CellPoint → ℂ) (j : ℕ) (C : ℝ) : Prop :=
  ∀ {e}, e ∈ Icc (-δ) δ → e ≠ 0 → ∀ {N : ℤ}, 0 < N → ∀ {a₀ b₀ σ}, Clock A B a₀ b₀ σ →
    ∃ z : ℤ → Paths a₀ b₀, Expansion N j z (alongLine F e σ N) C

include h in
theorem uniform_series (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ Uniform A B δ F j C := by
  obtain ⟨C,r,t⟩ := path_moment h j j
  refine ⟨2^j*C,by positivity,?_⟩
  intro e v u N p a₀ b₀ σ g
  obtain ⟨q,l⟩ := t v u g
  obtain ⟨s,d⟩ := fold_bound p (r:=0) (by simp [waveNo]) q
  exact ⟨_,s,d.trans (mul_le_mul_of_nonneg_left l (by positivity)),physical_value h v u g p⟩

theorem Expansion.enlarge {z : ℤ → Paths a₀ b₀} {f : ℝ → ℝ → ℂ} {C K : ℝ}
    (w : Expansion N j z f C) (r : C ≤ K) : Expansion N j z f K :=
  {w with bound := w.bound.trans r}

theorem Expansion.smul {z : ℤ → Paths a₀ b₀} {f : ℝ → ℝ → ℂ} {C : ℝ}
    (w : Expansion N j z f C) (d : ℂ) :
    Expansion N j (d • z) (fun t x => d * f t x) (‖d‖ * C) := by
  obtain ⟨s,p⟩ := PhaseLinear.order_ratio (g:=d • z) (c:=‖d‖) w.sum
    (fun i => norm_smul d (z i))
  refine ⟨s,p.trans_le (mul_le_mul_of_nonneg_left w.bound (norm_nonneg _)),?_⟩
  intro τ x
  apply ((w.value τ x).mul_left d).congr_fun
  intro n
  rw [Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.fast_recover
#print axioms MigrationGeometry.Carrier.CellFourier.slow_recover
#print axioms MigrationGeometry.Carrier.CellFourier.recover_double
#print axioms MigrationGeometry.Carrier.CellFourier.recover_fold
#print axioms MigrationGeometry.Carrier.CellFourier.physical_value
#print axioms MigrationGeometry.Carrier.CellFourier.uniform_series
#print axioms MigrationGeometry.Carrier.CellFourier.Expansion.smul
