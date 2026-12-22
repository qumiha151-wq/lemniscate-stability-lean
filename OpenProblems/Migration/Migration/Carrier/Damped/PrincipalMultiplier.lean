import Migration.Carrier.Damped.SmallPowers

/-! # Uniform normalization and power decay for a varying principal coefficient -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable {S : ℝ} {β : Site → ℝ} {B : Site → ℂ}
variable (l : a ≤ b) {c w : Wiener.Field a b}

structure Multiplier (l : a ≤ b) (N : ℤ) (j : ℕ) (d : ℝ)
    (c w : Wiener.Field a b) (K : ℝ) : Prop where
  regular : Classical 4 c
  space : ∀ i ≤ 4, Cap N j (jet i c) K
  time : Time l c ((d:ℂ) • w)
  bound : Cap N j w K

theorem bounded_derivatives (p : Cap N (j+k) f K) (m : i ≤ k) :
    Cap N j (jet i f) K := by
  induction i generalizing k f with
  | zero =>
    rw [zero_jet]
    exact lower_cap p (Nat.le_add_right j k)
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨g,d,e⟩ := Terminal.slice_step p
      have u : jet (i+1) f = jet i g := by
        funext y
        rw [jet,iteratedDeriv_succ',
          show deriv (Terminal.slice f y.1) = Terminal.slice g y.1
            from funext fun x => (e y.1 x).deriv]
        rfl
      rw [u]
      exact ih (k:=k) d (Nat.le_of_succ_le_succ m)

theorem cap_classical (p : Cap N (j+k) f K) : Classical k f :=
  fun t => ((Terminal.cap_spatial p t).lower (Nat.le_add_left k j)).smooth

theorem smooth_cpx (h : Smooth β) : Smooth (cpx β) :=
  h.comp (k:=fun r => (r:ℂ)) (fun _ _ => Complex.ofRealCLM.contDiff.contDiffAt)

theorem derivative_time (h : Smooth B) (l : a ≤ b) (u : Icc a b ⊆ Icc 0 S) (N : ℤ) :
    Time l (readAt B N) (readAt (diff ds B) N) := by
  intro t m x
  have v := Ioo_subset_Icc_self m
  have r := h.in_t (u v).1 ((N:ℝ)⁻¹*x) x
  unfold atTime readAt observe
  rw [projIcc_of_mem l v]
  apply r.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds m.1 m.2] with s k
  rw [projIcc_of_mem l (Ioo_subset_Icc_self k)]

end

/-! ## Normalization of arbitrary smooth positive leading coefficients -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable {S : ℝ} {β : Site → ℝ} {B : Site → ℂ}
variable (l : a ≤ b) {c w : Wiener.Field a b}

variable {α : Site → ℝ}

def defectCoefficient (d : ℝ) (α : Site → ℝ) (p : Site) := 1 - α p / d

def driftField (d : ℝ) (β : Site → ℝ) (N : ℤ) : Wiener.Field a b :=
  (d:ℂ)⁻¹ • readAt (diff ds (cpx β)) N

theorem defect_smooth (h : Smooth α) (d : ℝ) :
    Smooth (defectCoefficient d α) :=
  h.comp (k:=fun t => 1-t/d) (fun _ _ =>
    contDiffAt_const.sub (contDiffAt_id.div_const d))

theorem normalize (h : Smooth α) (v : ∀ q : Site, q.1 ∈ Icc 0 S → 0 < α q) :
    ∃ d, 0 < d ∧ permitted S (defectCoefficient d α) := by
  obtain ⟨C,l,w⟩ := (smooth_cpx h).bounded S
  refine ⟨C+1,by positivity,?_⟩
  intro p u
  have c := w p u
  rw [cpx,Complex.norm_of_nonneg (v p u).le] at c
  have e : 0 < C+1 := by positivity
  exact ⟨sub_pos.mpr ((div_lt_one e).mpr (by linarith)),
    sub_lt_self 1 (div_pos (v p u) e)⟩

theorem uniform_multiplier (h : Smooth β) (p : 0 < d) (S : ℝ) (j : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ {a b : ℝ} (l : a ≤ b), Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      Multiplier l N j d (material β N) (driftField d β N) K := by
  have u := smooth_cpx h
  obtain ⟨M,r,s⟩ := u.uniform S (j+4)
  obtain ⟨T,t,y⟩ := (u.diff ds).uniform S j
  refine ⟨M+‖(d:ℂ)⁻¹‖*T,by positivity,?_⟩
  intro a b l k N n
  have z := s k n
  refine ⟨cap_classical z,fun _ d =>
    (bounded_derivatives z d).enlarge (le_add_of_nonneg_right (by positivity)),?_,?_⟩
  · rw [driftField,smul_inv_smul₀ (by exact_mod_cast p.ne' : (d:ℂ) ≠ 0)]
    exact derivative_time u l k N
  exact ((y k n).smul _).enlarge (le_add_of_nonneg_left r)

end

/-! ## One multiplier bound and one truncation degree for all periods -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable {S : ℝ} {β : Site → ℝ} {B : Site → ℂ}
variable (l : a ≤ b) {c w : Wiener.Field a b}

variable {α : Site → ℝ}


theorem normalize_field (α : Site → ℝ) (d : ℝ) (N : ℤ) :
    1-material (a:=a) (b:=b) (defectCoefficient d α) N = (d:ℂ)⁻¹ • material α N := by
  funext p
  simp only [material,readAt,cpx,defectCoefficient,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,sub_sub_cancel,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

theorem common_coefficients (h : Smooth α)
    (v : ∀ q : Site, q.1 ∈ Icc 0 S → 0 < α q) (j : ℕ) :
    ∃ (d K : ℝ) (k : ℕ), 0 < d ∧ 0 ≤ K ∧ 0 < k ∧
    ∀ {a b : ℝ} (l : a ≤ b), Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      ∃ c w : Wiener.Field a b, 1-c = (d:ℂ)⁻¹ • material α N ∧
        Multiplier l N j d c w K ∧ Cap N j (c^k) (1/4) := by
  obtain ⟨d,p,e⟩ := normalize h v
  have y := defect_smooth h d
  obtain ⟨K,z,t⟩ := uniform_multiplier y p S j
  obtain ⟨k,m,u⟩ := small_power y e j (δ:=1/4) (by norm_num)
  exact ⟨d,K,k,p,z,m,fun {_ _} l q {N} n =>
    ⟨_,_,normalize_field α d N,t l q n,u q n⟩⟩

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.bounded_derivatives
#print axioms MigrationGeometry.Carrier.Damped.derivative_time
#print axioms MigrationGeometry.Carrier.Damped.normalize
#print axioms MigrationGeometry.Carrier.Damped.uniform_multiplier
#print axioms MigrationGeometry.Carrier.Damped.common_coefficients
