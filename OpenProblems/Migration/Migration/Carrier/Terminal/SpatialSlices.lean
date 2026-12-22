import Migration.Carrier.Release.EmbeddedRelease

/-! # Reading full spatial regularity at both endpoints without differentiating in time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Terminal

section
open Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}

variable {u v : ℝ → ℂ}

structure Spatial (j : ℕ) (u : ℝ → ℂ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ j u
  bound : ∀ i ≤ j, ∀ x, ‖iteratedDeriv i u x‖ ≤ M

theorem Spatial.enlarge (s : Spatial j u M) (v : M ≤ K) : Spatial j u K :=
  ⟨s.smooth,fun i l x => (s.bound i l x).trans v⟩

theorem Spatial.lower (s : Spatial j u M) (l : i ≤ j) : Spatial i u M :=
  ⟨s.smooth.of_le (by exact_mod_cast l), fun _ k => s.bound _ (k.trans l)⟩

theorem Spatial.add (s : Spatial j u M) (r : Spatial j v K) : Spatial j (u+v) (M+K) := by
  refine ⟨s.smooth.add r.smooth,?_⟩
  intro i h x
  rw [iteratedDeriv_add (s.lower h).smooth.contDiffAt (r.lower h).smooth.contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (s.bound i h x) (r.bound i h x))

theorem Spatial.sub (s : Spatial j u M) (r : Spatial j v K) : Spatial j (u-v) (M+K) := by
  refine ⟨s.smooth.sub r.smooth,?_⟩
  intro i h x
  rw [iteratedDeriv_sub (s.lower h).smooth.contDiffAt (r.lower h).smooth.contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (s.bound i h x) (r.bound i h x))

theorem Spatial.zero_order (s : Continuous u) (r : ∀ x, ‖u x‖ ≤ M) : Spatial 0 u M := by
  refine ⟨by simpa using s,?_⟩
  rintro i h
  obtain rfl := Nat.eq_zero_of_le_zero h
  simpa only [iteratedDeriv_zero] using r

theorem Spatial.step (d : Differentiable ℝ u) (s : ∀ x, ‖u x‖ ≤ M)
    (l : Spatial j (deriv u) K) : Spatial (j+1) u (max M K) := by
  constructor
  · rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
    exact ⟨d,by simp,l.smooth⟩
  rintro (_|i) h x
  · rw [iteratedDeriv_zero]
    exact (s x).trans (le_max_left _ _)
  rw [iteratedDeriv_succ']
  exact (l.bound i (Nat.le_of_succ_le_succ h) x).trans (le_max_right _ _)

end

/-! ## Reading the full spatial order of a Wiener field on every closed time slice -/

section
open Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}

def slice (f : Field a b) (τ : Icc a b) (x : ℝ) := f (τ,x)

theorem lower_symbol (s : OrderSum (LongPeriod.weight N) (j+1) p) :
    OrderSum (LongPeriod.weight N) j (scalarTerm N 1 p) ∧
    orderNorm (LongPeriod.weight N) j (scalarTerm N 1 p) ≤ orderNorm (LongPeriod.weight N) (j+1) p := by
  have b (m : ℤ) : LongPeriod.weight N m ^ j * ‖scalarTerm N 1 p m‖ ≤
      LongPeriod.weight N m ^ (j+1) * ‖p m‖ := by
    rw [pow_succ _ j]
    simp only [scalarTerm,pow_one,norm_smul,TwoModes.symbolN,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    have v := weight_one N m
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
      (pow_nonneg (zero_le_one.trans v) _)
  have t : OrderSum (LongPeriod.weight N) j (scalarTerm N 1 p) :=
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one N m)) _) (norm_nonneg _)) b s
  exact ⟨t,t.tsum_le_tsum b s⟩

theorem slice_eq (p : ℤ → Paths a b) (τ : Icc a b) (N : ℤ) :
    slice (view N p) τ = signal N (τ.property.1.trans τ.property.2) p τ :=
  funext fun x => (signal_eq _ _ _ τ x).symm

theorem slice_cont (h : Cap N j f M) (τ : Icc a b) : Continuous (slice f τ) := by
  obtain ⟨p,s,rfl,_⟩ := h
  rw [slice_eq]
  exact (signal_joint _ s).comp (f:=fun x => ((τ:ℝ),x)) (continuous_const.prodMk continuous_id)

theorem slice_step (h : Cap N (j+1) f M) :
    ∃ g, Cap N j g M ∧ ∀ τ : Icc a b, ∀ x,
      HasDerivAt (slice f τ) (slice g τ x) x := by
  obtain ⟨p,s,rfl,k⟩ := h
  obtain ⟨d,r⟩ := lower_symbol s
  refine ⟨view N (scalarTerm N 1 p),⟨_,d,rfl,r.trans k⟩,?_⟩
  intro t x
  have z : scalarTerm N 0 p = p := by funext i; simp [scalarTerm]
  have g := signal_space (t.property.1.trans t.property.2) x
    (show OrderSum (LongPeriod.weight N) (j+1) (scalarTerm N 0 p) by rwa [z]) d t
  rw [z] at g
  rw [slice_eq,slice_eq]
  exact g

theorem cap_spatial (h : Cap N j f M) (τ : Icc a b) : Spatial j (slice f τ) M := by
  induction j generalizing f with
  | zero => exact Spatial.zero_order (slice_cont h τ) (fun x => h.point (τ,x))
  | succ i ih =>
    obtain ⟨g,k,w⟩ := slice_step h
    have l : Spatial i (deriv (slice f τ)) M := by
      rw [show deriv (slice f τ) = slice g τ from funext fun x => (w τ x).deriv]
      exact ih k
    exact (Spatial.step (fun x => (w τ x).differentiableAt) (fun x => h.point (τ,x)) l).enlarge
      (max_le le_rfl le_rfl)

end

end Terminal

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Terminal.Spatial.step
#print axioms MigrationGeometry.Carrier.Terminal.Spatial.add
#print axioms MigrationGeometry.Carrier.Terminal.Spatial.sub
#print axioms MigrationGeometry.Carrier.Terminal.slice_step
#print axioms MigrationGeometry.Carrier.Terminal.cap_spatial
