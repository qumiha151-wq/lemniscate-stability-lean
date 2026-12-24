import Migration.Carrier.RegularCorrection.CorrectionBall

/-! # A weighted Fourier algebra for the real nonlinear terms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace FieldAlgebra

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

abbrev Field := ℝ → ℝ → ℝ

class Valid (k : ℕ) (N : ℝ) : Prop where
  n : 2≤N
  a : 2≤k

def Size (k : ℕ) (N : ℝ) (ℓ : ℕ) (A : ℝ) (F : Field) : Prop :=
  ∃ U, Trace U (fun t q => ↑(F t q)) ∧
    ∀ ξ q, ‖U ξ q‖ ≤ A*TimeAlgebra.weight ℓ k N ξ

namespace Size

theorem pos (h : Size k N ℓ A F) : 0≤A := by
  obtain ⟨U,_,g⟩ := h
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (g 0 0)) (weight_pos _ _ _ _)

theorem mono (h : Size k N ℓ A F) (e : A≤B) : Size k N ℓ B F := by
  obtain ⟨U,t,g⟩ := h
  exact ⟨U,t,fun ξ q => (g ξ q).trans (mul_le_mul_of_nonneg_right e (weight_pos _ _ _ _).le)⟩

theorem congr (h : Size k N ℓ A F) (e : ∀ t q, F t q=G t q) : Size k N ℓ A G :=
  (funext fun t => funext (e t) : F=G) ▸ h

theorem zero (k : ℕ) (N : ℝ) (ℓ : ℕ) : Size k N ℓ 0 0 := by
  refine ⟨fun _ _ => 0,⟨continuous_const,fun _ => integrable_zero _ _ _,?_⟩,?_⟩
  · intro t q
    simp [inverse_zero]
  intro ξ q; simp

theorem add (h : Size k N ℓ A F) (v : Size k N ℓ B G) : Size k N ℓ (A+B) (F+G) := by
  obtain ⟨U,t,g⟩ := h
  obtain ⟨V,s,f⟩ := v
  refine ⟨fun η q => U η q+V η q,?_,fun ξ q => ?_⟩
  · simpa only [Pi.add_apply,Complex.ofReal_add] using t.add s
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (g _ _) (f _ _))

theorem smul (h : Size k N ℓ A F) (x : ℝ) : Size k N ℓ (|x| *A) (x • F) := by
  obtain ⟨U,t,g⟩ := h
  refine ⟨fun η q => (x:ℂ)*U η q,?_,fun ξ q => ?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul] using t.scale x
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (g _ _) (abs_nonneg _)

theorem neg (h : Size k N ℓ A F) : Size k N ℓ A (-F) := by simpa using h.smul (-1)
theorem sub (h : Size k N ℓ A F) (v : Size k N ℓ B G) : Size k N ℓ (A+B) (F-G) := by
  simpa only [sub_eq_add_neg] using h.add v.neg

theorem raise (h : Size k N 0 A F) (ℓ : ℕ) : Size k N ℓ A F := by
  have y := h.pos
  obtain ⟨U,t,g⟩ := h
  refine ⟨U,t,fun ξ q => (g ξ q).trans (mul_le_mul_of_nonneg_left ?_ y)⟩
  rw [weight_zero,TimeAlgebra.weight]
  exact le_mul_of_one_le_left (envelope_pos _ _ _).le (one_le_pow₀ (μ_ge_one _))

theorem represent (h : Size k N ℓ A F) : ∃ U, Represents ℓ k N 0 A F U := by
  obtain ⟨U,t,g⟩ := h
  exact ⟨U,t.joint,g,fun x q => by simpa [damp] using t.time x q⟩

end Size

end

/-! ## Products, spatial coefficients and pointwise evaluation -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

namespace Size

theorem space (h : Size k N ℓ A F) (c : Continuous d) (b : ∀ q, |d q| ≤ B) :
    Size k N ℓ (B*A) (fun t q => d q*F t q) := by
  obtain ⟨U,r,g⟩ := h
  refine ⟨fun ξ q => ↑(d q)*U ξ q,⟨?_,?_,?_⟩,fun ξ q => ?_⟩
  · exact (Complex.continuous_ofReal.comp (c.comp continuous_snd)).mul r.joint
  · exact fun q => (r.int q).const_mul _
  · intro t q
    rw [inverse_scale,r.time,Complex.ofReal_mul]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul (b _) (g _ _) (norm_nonneg _) ((abs_nonneg _).trans (b q))

variable [v : Valid k N]

theorem of_rep (h : Represents ℓ k N 0 A F U) (j : ℓ≤2) : Size k N ℓ A F :=
  ⟨U,⟨h.cont,h.integrable v.n v.a j,fun t q => by simpa [damp] using h.exact_at t q⟩,h.bound⟩

theorem mul (h : Size k N 0 A F) (g : Size k N ℓ B G) (j : ℓ≤2 := by decide) :
    Size k N ℓ (factor k N*A*B) (F*G) := by
  obtain ⟨U,p⟩ := h.represent
  obtain ⟨V,r⟩ := g.represent
  apply of_rep (U:=TimeAlgebra.product U V) _ j
  rw [← show (0:ℝ)+0=0 from add_zero _]
  exact p.mul r v.n v.a j

theorem eval (h : Size k N 0 A F) (t q : ℝ) : |F t q| ≤ A*(8*log N) := by
  have p := h.pos
  obtain ⟨U,r,g⟩ := h
  have i : 1≤k := le_trans (by decide : 1≤2) v.a
  rw [← Real.norm_eq_abs,← Complex.norm_real,← r.time,inverse,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
  refine (norm_integral_le_of_norm_le ((envelope_integrable v.n i).const_mul A) ?_).trans ?_
  · refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul,kernel_norm,one_mul]
    simpa only [weight_zero] using g ξ q
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (TimeAlgebra.mass v.n i) p

end Size

end

/-! ## The real part of every solution component and its increments -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

open MovingSolver

def degree : SpectralData.Part → ℕ
  | .turn | .second true | .current true | .quotient true => 1
  | _ => 0

theorem degree_bound (k : ℕ) (N : ℝ) (i : SpectralData.Part) (ξ : ℝ) :
    SpectralData.Part.size k N i ξ ≤ weight (degree i) k N ξ := by
  cases i with
  | height => simpa [degree,SpectralData.Part.size,weight_zero] using negative_le 1 k N ξ
  | second b | current b | quotient b => cases b <;> simp [degree,SpectralData.Part.size,weight_zero]
  | _ => simp [degree,SpectralData.Part.size,weight_zero]

def field (k : ℕ) (N : ℝ) (i : SpectralData.Part) (x : Solution) : Field :=
  fun t q => (value k N x i t q).re

variable [v : Valid k N] (i' : SpectralData.Part)

theorem field_size (x : Solution) : Size k N (degree i') ‖x‖ (field k N i' x) := by
  have g := output_profile k N (realProjection x) i'
  have m := LowHeight.profile_trace g (part_int v.n v.a i')
  have p : ‖realProjection x‖≤‖x‖ := projectAll_norm x
  refine ⟨_,⟨g.joint,m.int,real_read v.n v.a x i'⟩,fun ξ q => ?_⟩
  exact (g.bound ξ q).trans ((mul_le_mul_of_nonneg_left (degree_bound k N i' ξ)
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right p (weight_pos _ _ _ _).le))

theorem field_sub (x y : Solution) : field k N i' (x-y)=field k N i' x-field k N i' y := by
  funext t q
  have e := value_add v.n v.a (x-y) y i' t q
  rw [sub_add_cancel] at e
  simp only [field,Pi.sub_apply,e,Complex.add_re,add_sub_cancel_right]

theorem field_change (x y : Solution) :
    Size k N (degree i') ‖x-y‖ (field k N i' x-field k N i' y) := by
  rw [← field_sub]
  exact field_size i' _

theorem field_zero : field k N i' 0=0 := by
  simpa using field_sub (k:=k) (N:=N) i' 0 0

theorem field_parity (x : Solution) (t : ℝ) :
    Parity i'.sign (fun q => ↑(field k N i' x t q)) := by
  have h := (output_profile k N (realProjection x) i').parity
  have e : (fun q => (field k N i' x t q:ℂ)) = value k N (realProjection x) i' t :=
    funext fun q => (real_read v.n v.a x i' t q).symm
  rw [e]
  constructor
  · intro q
    unfold value
    simp_rw [fun ξ => (h ξ).per q]
  intro q
  unfold value
  simp_rw [fun ξ => (h ξ).flip q]
  exact inverse_scale _ _ _

end

/-! ## Unique encoding of the five real source components -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

open LowHeight (order)

theorem order_size (k : ℕ) (N : ℝ) (i : Port) :
    Port.size (envelope k N) i = weight (order i) k N := by
  cases i <;> funext ξ <;> simp [Port.size,order,TimeAlgebra.weight,mul_comm]

abbrev Fields := Port → Field

def Fits (k : ℕ) (N K : ℝ) (f : Fields) : Prop :=
  ∀ i, Size k N (order i) K (f i) ∧ ∀ t, Parity i.sign (fun q => ↑(f i t q))

def Encodes (k : ℕ) (N : ℝ) (f : Fields) (u : Source) : Prop :=
  ∀ i, Trace (raw (envelope k N) u i) (fun t q => ↑(f i t q))

variable {f g : Fields}

theorem Encodes.at_time (h : Encodes k N f u) (i : Port) (t q : ℝ) :
    physical (envelope k N) u i t q=↑(f i t q) := (h i).time t q

theorem Encodes.unique (h : Encodes k N f u) (b : Encodes k N f v) : u=v :=
  raw_injective (X:=envelope k N) ⟨envelope_cont _ _,envelope_pos _ _⟩
    (funext fun i => (h i).unique (b i))

theorem Encodes.sub (h : Encodes k N f u) (b : Encodes k N g v) :
    Encodes k N (f-g) (u-v) := by
  intro i
  have e := (h i).add ((b i).scale (-1))
  rw [sub_eq_add_neg (a:=u),← neg_one_smul ℂ v]
  change Trace (fun ξ q => raw _ (u + (-1:ℂ) • v) i ξ q) _
  simpa only [Complex.ofReal_add,Complex.ofReal_neg,raw_add,raw_smul,Pi.sub_apply,Complex.ofReal_sub,neg_one_mul,sub_eq_add_neg]
    using e

theorem Fits.encode (h : Fits k N K f) : ∃ u, ‖u‖≤K ∧ Encodes k N f u := by
  choose W t b using fun i => (h i).1
  have m : ∀ i, Profile i.sign (Port.size (envelope k N) i) K (W i) := by
    intro i
    rw [order_size]
    exact ⟨(t i).joint,SlowSource.trace_parity (t i) (h i).2,b i⟩
  obtain ⟨u,p,e⟩ := pack_source ⟨envelope_cont k N,envelope_pos _ _⟩ W m
  refine ⟨u,p,?_⟩
  unfold Encodes
  rw [e]
  exact t

theorem Encodes.le (h : Encodes k N f u) (b : Fits k N K f) : ‖u‖≤K := by
  obtain ⟨v,p,e⟩ := b.encode
  rwa [h.unique e]

end

/-! ## Extending real source formulas on a closed ball to a map of Banach spaces -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

theorem Encodes.add {f g : Fields} (h : Encodes k N f u) (b : Encodes k N g v) :
    Encodes k N (f+g) (u+v) := by
  intro i
  change Trace (fun ξ q => raw _ (u+v) i ξ q) _
  simpa only [raw_add,Pi.add_apply,Complex.ofReal_add] using (h i).add (b i)

/-- Values outside the ball play no role. No global inverse of a nonlinear coefficient
is required when defining the map used in the contraction theorem. -/
theorem compile {f : Solution → Fields} (r : 0≤A) (h : Fits k N B (f 0))
    (b : ∀ x y : Solution, ‖x‖≤A → ‖y‖≤A → Fits k N (K*‖x-y‖) (f x-f y)) :
    ∃ g : Solution → Source, RegularCorrection.Bounds A B K g ∧
      ∀ x, ‖x‖≤A → Encodes k N (f x) (g x) := by
  classical
  have m : ‖(0:Solution)‖≤A := by simpa using r
  obtain ⟨u,p,e⟩ := h.encode
  have w : ∀ x : Solution, ∃ v : Source, ‖x‖≤A → Encodes k N (f x) v := by
    intro x
    by_cases d : ‖x‖≤A
    · obtain ⟨v,_,c⟩ := (b x 0 d m).encode
      exact ⟨v+u,fun _ => by simpa only [sub_add_cancel] using c.add e⟩
    exact ⟨0,fun i => (d i).elim⟩
  choose g t using w
  exact ⟨g,⟨(t 0 m).le h,fun x y hx hy => ((t x hx).sub (t y hy)).le (b x y hx hy)⟩,t⟩

theorem corrected_fields {f : Solution → Fields} (r : 0≤RegularCorrection.radius N κ)
    (s : RegularCorrection.CanCorrect k N κ d F B)
    (h : Fits k N (B*RegularCorrection.initial N κ) (f 0))
    (b : ∀ x y : Solution, ‖x‖≤RegularCorrection.radius N κ → ‖y‖≤RegularCorrection.radius N κ →
      Fits k N (B*RegularCorrection.variation N κ*‖x-y‖) (f x-f y)) :
    ∃ x : Solution, ‖x‖≤RegularCorrection.radius N κ ∧
      ∃ g, RegularCorrection.Satisfies k N d F g x ∧ Encodes k N (f x) (g x) := by
  obtain ⟨g,w,t⟩ := compile r h b
  obtain ⟨x,p,e⟩ := s g w
  exact ⟨x,p,g,e,t x p⟩

end

end FieldAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.pos
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.mono
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.zero
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.add
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.smul
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.raise
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.represent
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.space
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.mul
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.eval
#print axioms MigrationGeometry.Carrier.FieldAlgebra.degree_bound
#print axioms MigrationGeometry.Carrier.FieldAlgebra.field_size
#print axioms MigrationGeometry.Carrier.FieldAlgebra.field_change
#print axioms MigrationGeometry.Carrier.FieldAlgebra.field_zero
#print axioms MigrationGeometry.Carrier.FieldAlgebra.field_parity
#print axioms MigrationGeometry.Carrier.FieldAlgebra.order_size
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Encodes.unique
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Encodes.sub
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Fits.encode
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Encodes.le
#print axioms MigrationGeometry.Carrier.FieldAlgebra.compile
#print axioms MigrationGeometry.Carrier.FieldAlgebra.corrected_fields
