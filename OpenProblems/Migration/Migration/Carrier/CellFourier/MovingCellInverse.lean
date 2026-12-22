import Migration.Carrier.CellFourier.LowerColumnAction

/-! # The common coefficient inverse supplied by the moving-cell differential -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Modulation
variable {A B δ e : ℝ} {R : Remainders} {j : ℕ}

def position {E : Type*} [Zero E] (z : E) : Fin 6 → E × E × E × E × E × E
  | 0 => (z,0,0,0,0,0)
  | 1 => (0,z,0,0,0,0)
  | 2 => (0,0,z,0,0,0)
  | 3 => (0,0,0,z,0,0)
  | 4 => (0,0,0,0,z,0)
  | 5 => (0,0,0,0,0,z)

def lowColumn (R : Remainders) (i : Bool) : Fin 3 → CellPoint → ℂ
  | 0 => fun p => R.slope p (PhaseLinear.axis i / drift)
  | 1 => fun p => R.low p (Horizontal.secondTime (PhaseLinear.axis i) 0)
  | 2 => fun p => R.low p (Horizontal.secondTime 0 (PhaseLinear.axis i))

def column (R : Remainders) : Column → CellPoint → ℂ
  | .inl (r,i) => lowColumn R i r
  | .inr (.inl (r,i)) => fun p => R.high p (position (PhaseLinear.axis i) r)
  | .inr (.inr r) => fun p => R.normal p (position (1 : ℝ) r)

theorem test_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : CellPoint → E →L[ℝ] ℝ} (h : Coefficient (Icc A B) δ T) (x : E) :
    Coefficient (Icc A B) δ (fun p => (T p x : ℂ)) := by
  have s : ∀ p ∈ region (Icc A B) δ, ContDiffAt ℝ ∞ (fun y => (T y x : ℂ)) p :=
    fun p hp => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((h.smooth p hp).clm_apply contDiffAt_const)
  refine ⟨s,compact_jets (isCompact_Icc.prod (compact_box isCompact_Icc))
    (fun p hp => s _ ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e v b t u a y
    simp only [h.fast e v b t u a y]
  intro e v b t u y a
  simp only [h.slow e v b t u y a]

theorem column_smooth (h : R.Controlled (Icc A B) δ) (p : Column) :
    Coefficient (Icc A B) δ (column R p) := by
  rcases p with (⟨r,i⟩ | ⟨r,i⟩ | r)
  · fin_cases r
    · exact test_vector h.slope _
    · exact test_vector h.low _
    exact test_vector h.low _
  · exact test_vector h.high _
  exact test_vector h.normal _

theorem column_series (h : R.Controlled (Icc A B) δ) (j : ℕ) :
    ∃ M : Column → ℝ, (∀ i, 0 ≤ M i) ∧ ∀ i, Uniform A B δ (column R i) j (M i) := by
  choose M s u using fun i => uniform_series (column_smooth h i) j
  exact ⟨M,s,u⟩

end

/-! ## A uniform actual coefficient family for the perturbed right inverse -/

section

open Modulation
variable {A B δ e : ℝ} {R : Remainders} {j : ℕ}

open Frequency Evolution LongPeriod PhaseLinear
variable {a b d : ℝ} {H : Tangent} {N : ℤ} {Y : ℝ → ℝ → ℂ}
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

structure Matrix (R : Remainders) (N : ℤ) (a b : ℝ) (j : ℕ) (M : Column → ℝ) where
  W : Column → ℤ → Paths a b
  expands : ∀ i, Expansion N j (W i)
    (alongLine (column R i) (N:ℝ)⁻¹ (TwoModes.rate N) N) (M i)

variable {M : Column → ℝ}

def law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Evolution.Scale a b E} (T : Times S) (P : Matrix R N a b j M) :=
  Assembly.principal T g c + correction T N P.W

structure Answer (R : Remainders) (j : ℕ) (M : Column → ℝ) (η C L J : ℝ) where
  matrix : Matrix R N a b j M
  sup : Assembly.Output a b (Paths a b)
  mass : Assembly.Output a b (Data a b)
  proof : Assembly.Inverse N (law g c (supTimes a b) matrix)
    (law g c (massTimes a b) matrix) sup mass j η C L J

theorem admissible (v : 0 < δ) :
    ∀ᶠ N : ℤ in atTop, (N:ℝ)⁻¹ ∈ Icc (-δ) δ := by
  have t : Tendsto (fun N : ℤ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
  exact t.eventually (Icc_mem_nhds (neg_neg_of_pos v) v)

theorem column_inverse (l : A < B) (v : 0 < δ)
    (h : R.Controlled (Icc A B) δ) (j : ℕ) :
    ∃ (M : Column → ℝ) (η C L J : ℝ), (∀ i, 0 ≤ M i) ∧ 0 < η ∧ η ≤ 1/2 ∧
    0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧ ∀ᶠ N : ℤ in atTop,
      0 < N ∧ (N:ℝ)⁻¹ ∈ Icc (-δ) δ ∧ ∀ {a b} (g : Dilation A B a b (TwoModes.rate N)),
        Nonempty (Answer g c R j M η C L J) := by
  obtain ⟨M,p,r⟩ := column_series h j
  obtain ⟨η,C,L,J,t,u,a₁,a₂,a₃,b⟩ := Assembly.uniform_inverse c l j (partCost M)
  refine ⟨M,η,C,L,J,p,t,u,a₁,a₂,a₃,?_⟩
  filter_upwards [b,admissible v] with N s w
  refine ⟨s.1,w,?_⟩
  intro a b g
  have z : (N:ℝ)⁻¹ ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr s.1.ne')
  choose W hW using fun i => r i w z s.1 g.clock
  obtain ⟨F,G,q⟩ := s.2 g (compatible s.1 t u hW)
  exact ⟨⟨⟨W,hW⟩,F,G,q⟩⟩

end

/-! ## One regular phase supplies the matrix, the error and the exact inverse -/

section

open Modulation
variable {A B δ e : ℝ} {R : Remainders} {j : ℕ}

open Frequency Evolution LongPeriod PhaseLinear
variable {a b d : ℝ} {H : Tangent} {N : ℤ} {Y : ℝ → ℝ → ℂ}
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

structure Linearization (Y : ℝ → ℝ → ℂ) (A B : ℝ) where
  δ : ℝ
  control : Control Y (Icc A B) δ
  H : Tangent
  fits : H.Fits Y A B
  d : ℝ
  rate : Rate H.c A B d
  R : Remainders
  bounds : R.Controlled (Icc A B) δ
  differential : ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ Icc A B →
    ∀ x U (V : ℝ → Jet) w,
    (∀ y, ContDiffAt ℝ ∞ (Function.uncurry U) (τ,y)) → ContDiff ℝ ∞ (V τ).v →
    HasDerivAt (fun s => (V s).v x) w τ →
    HasDerivAt (fun s => normalized Y (Modulation.perturb (track Y e) (both Y e U V) s) e τ x)
      (R.value Y U V w e τ x) 0

theorem linearization {ε : ℝ} (s : 0 < ε) (l : A ≤ B)
    (h : RegularOn Y (Icc (A-ε) (B+ε))) (p : Modulation.Cyclic Y) (f : Follows Y (Icc A B)) :
    Nonempty (Linearization Y A B) := by
  have q : Icc A B ⊆ Icc (A-ε) (B+ε) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have u : RegularOn Y (Icc A B) :=
    ⟨fun t ht => h.smooth t (q ht),fun t ht => h.regular t (q ht)⟩
  obtain ⟨δ,b⟩ := u.control isCompact_Icc
  obtain ⟨H,v⟩ := regular_tangent s l h p
  obtain ⟨d,w⟩ := H.rate A B
  obtain ⟨R,r,a⟩ := physical_linearization b p isCompact_Icc f
  exact ⟨⟨δ,b,H,v,d,w,R,r,a⟩⟩

theorem moving_inverse {ε : ℝ} (s : 0 < ε) (l : A < B)
    (h : RegularOn Y (Icc (A-ε) (B+ε))) (p : Modulation.Cyclic Y) (f : Follows Y (Icc A B)) :
    ∃ D : Linearization Y A B, ∀ j : ℕ, ∃ (M : Column → ℝ) (η C L J K : ℝ),
    (∀ i, 0 ≤ M i) ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ K ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ (N:ℝ)⁻¹ ∈ Icc (-D.δ) D.δ ∧
    ∀ {a b} (g : Dilation A B a b (TwoModes.rate N)),
      Nonempty (Answer g D.rate D.R j M η C L J) ∧
      ∃ z : ℤ → Paths a b, Expansion N j z (errorField Y (N:ℝ)⁻¹) (K * (N:ℝ)⁻¹^2) := by
  obtain ⟨D⟩ := linearization s l.le h p f
  refine ⟨D,?_⟩
  intro j
  obtain ⟨M,η,C,L,J,m,v,u,b₁,b₂,b₃,r⟩ :=
    column_inverse D.rate l D.control.pos D.bounds j
  obtain ⟨K,k,z⟩ := defect_series D.control p f j
  refine ⟨M,η,C,L,J,K,m,v,u,b₁,b₂,b₃,k,?_⟩
  filter_upwards [r] with N a
  exact ⟨a.1,a.2.1,fun g => ⟨a.2.2 g,z a.1 a.2.1 g.clock⟩⟩

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.column_smooth
#print axioms MigrationGeometry.Carrier.CellFourier.column_series
#print axioms MigrationGeometry.Carrier.CellFourier.column_inverse
#print axioms MigrationGeometry.Carrier.CellFourier.moving_inverse
