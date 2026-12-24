import Migration.Carrier.LowHeight.SlowSpectrum

/-! # Moving coefficients act linearly without losing the low temporal moment -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowHeight

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}

def invert (U : ℝ → ℝ → ℂ) (t q : ℝ) := TimeFourier.inverse (fun η => U η q) t

def Maps (P : Source → ℝ → ℝ → ℂ) :=
  ∀ (a : ℂ) (u v : Source) (η q : ℝ), P (a • u+v) η q=a*P u η q+P v η q

structure Channel (σ : ℂ) (X : ℝ → ℝ) (K : ℝ) (P : Source → ℝ → ℝ → ℂ) : Prop where
  size : 0≤K
  profile : ∀ u, Profile σ X (K*‖u‖) (P u)
  map : Maps P

theorem profile_trace (h : Profile σ X K U) (i : Integrable X) : Trace U (invert U) := by
  refine ⟨h.joint,fun q => ?_,fun _ _ => rfl⟩
  have m : Continuous (fun η => U η q) := h.joint.comp (continuous_id.prodMk continuous_const)
  exact (i.const_mul K).mono' m.aestronglyMeasurable (Eventually.of_forall fun η => h.bound η q)

namespace Channel

theorem trace (h : Channel σ X K P) (i : Integrable X) (u : Source) :
    Trace (P u) (invert (P u)) := profile_trace (h.profile u) i

theorem mono (h : Channel σ X K P) (m : Envelope X) (i : K≤A) : Channel σ X A P :=
  ⟨h.size.trans i,fun u => (h.profile u).mono m (mul_le_mul_of_nonneg_right i (norm_nonneg _)),h.map⟩

theorem widen (h : Channel σ X K P) (i : ∀ η, X η ≤ Y η) : Channel σ Y K P :=
  ⟨h.size,fun u => ⟨(h.profile u).joint,(h.profile u).parity,
    fun η q => ((h.profile u).bound η q).trans
      (mul_le_mul_of_nonneg_left (i η) (mul_nonneg h.size (norm_nonneg u)))⟩,h.map⟩

theorem add (h : Channel σ X K P) (b : Channel σ X A Q) :
    Channel σ X (K+A) (fun u η q => P u η q+Q u η q) := by
  refine ⟨add_nonneg h.size b.size,fun u => ⟨(h.profile u).joint.add (b.profile u).joint,
    fun η => ?_,fun η q => ?_⟩,?_⟩
  · have i := (h.profile u).parity η
    have j := (b.profile u).parity η
    exact ⟨i.per.add j.per,fun q => by rw [i.flip,j.flip,mul_add]⟩
  · apply ((norm_add_le _ _).trans (add_le_add ((h.profile u).bound _ _) ((b.profile u).bound _ _))).trans_eq
    ring
  intro a u v η q
  dsimp only
  rw [h.map _ _ _ _ _,b.map _ _ _ _ _]
  ring

theorem scale (h : Channel σ X K P) (a : ℂ) :
    Channel σ X (‖a‖*K) (fun u η q => a*P u η q) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.size,fun u => ⟨(h.profile u).joint.const_mul _,
    fun η => ?_,fun η q => ?_⟩,?_⟩
  · have i := (h.profile u).parity η
    exact ⟨fun q => congrArg (a*·) (i.per q),fun q => by rw [i.flip,mul_left_comm]⟩
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((h.profile u).bound _ _) (norm_nonneg _)).trans_eq (by ring)
  intro z u v η q
  dsimp only
  rw [h.map _ _ _ _ _]
  ring

theorem neg (h : Channel σ X K P) : Channel σ X K (fun u η q => -P u η q) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_mul] using h.scale (-1)

theorem sub (h : Channel σ X K P) (b : Channel σ X A Q) :
    Channel σ X (K+A) (fun u η q => P u η q-Q u η q) := by
  simpa only [sub_eq_add_neg] using h.add b.neg

end Channel

end

/-! ## Synthesis of linear families while retaining the first frequency moment -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}

structure Setting (k J : ℕ) (N B : ℝ) (c : ℕ → ℝ) (d : ℝ → ℝ) (l : ℝ) : Prop where
  n : 2≤N
  a : 2≤k
  r : k+55≤J
  thin : Thin N (frequency 0)
  time : SlowHeat.Parameters.Control J N B c d l

variable (b : Setting k J N B c d l)

theorem Setting.one (b : Setting k J N B c d l) : 1≤N := b.thin.one
theorem Setting.pos (b : Setting k J N B c d l) : 0<N := zero_lt_one.trans_le b.one
theorem Setting.actual (b : Setting k J N B c d l) (t : ℝ) : 0<d t :=
  (log_range b.time b.pos).2.2 t

theorem Setting.cost_pos (b : Setting k J N B c d l) (p : 0≤A) (s : 1≤S) :
    0≤transfer J k N B c A S := by
  have y := expense_pos (rate_one (cap_one J c) J) (1+k)
  have z := spread_nonneg b.one b.time s p
  have m := log_nonneg b.one
  unfold transfer TimeAlgebra.factor
  positivity

theorem Setting.integral (b : Setting k J N B c d l) (j : ℓ≤2) :
    Integrable (slow ℓ k N) := slow_int b.n b.a j

theorem Setting.env (b : Setting k J N B c d l) (ℓ : ℕ) : Envelope (slow ℓ k N) :=
  slow_env b.one ℓ k

variable {F : Source → ℝ → ℝ → ℝ → ℂ}

def send (d : ℝ → ℝ) (l : ℝ) (F : Source → ℝ → ℝ → ℝ → ℂ) (u : Source) :=
  TimeSynthesis.spectrum d l (F u)

include b in
theorem pass (p : 0≤A) (s : 1≤S) (e : ℓ≤2)
    (h : ∀ u, Slices N (A*‖u‖) S (slow ℓ k N) (F u))
    (i : ∀ u η δ, Parity σ (fun q => F u η q δ))
    (m : ∀ (a : ℂ) (u v : Source) η q δ, F (a • u+v) η q δ=a*F u η q δ+F v η q δ) :
    Channel σ (slow ℓ k N) (transfer J k N B c A S) (send d l F) ∧
      ∀ u, invert (send d l F u)=realize d (F u) := by
  have r := b.r
  have y (u : Source) := slow_sweep (h u) b.n b.a (by omega) b.time e
  refine ⟨⟨b.cost_pos p s,fun u => ?_,?_⟩,fun u => funext fun t =>
    funext ((y u).exact_at t)⟩
  · rw [←transfer_linear]
    exact ⟨(y u).joint,spectrum_parity (i u) _ _,(y u).bound⟩
  intro a u v η q
  exact spectrum_linear (h u) (h v) (h _) b.n (by omega) b.time
    (slow_one b.one e k) (b.integral e) (m a u v) η q

end

/-! ## A moving coefficient with an even angular profile acts on all the required low channels -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)

def modulate (d : ℝ → ℝ) (l : ℝ) (M : ℝ → ℝ → ℂ) (P : Source → ℝ → ℝ → ℂ) :=
  send d l (fun u => TimeSynthesis.product M (P u))

include b in
theorem multiply (e : ℓ≤2) (h : Channel σ (slow ℓ k N) K P)
    (m : Multiplier N A S M) (p : ∀ δ, Parity 1 (fun q => M q δ)) :
    Channel σ (slow ℓ k N) (transfer J k N B c A S*K) (modulate d l M P) ∧
      ∀ u t q, invert (modulate d l M P u) t q = M q (d t)*invert (P u) t q := by
  let F (u : Source) := TimeSynthesis.product M (P u)
  have j (u : Source) : Slices N (A*K*‖u‖) S (slow ℓ k N) (F u) := by
    rw [mul_assoc,mul_comm A]
    exact m.product_slices (mul_nonneg h.size (norm_nonneg _)) (h.profile u).joint
      (h.profile u).bound
  have y (u : Source) (η δ : ℝ) : Parity σ (fun q => F u η q δ) := by
    have i := (h.profile u).parity η
    constructor
    · intro q
      simp only [F,TimeSynthesis.product,i.per q,(p δ).per q]
    intro q
    simp only [F,TimeSynthesis.product,i.flip q,(p δ).flip q,one_mul,mul_assoc]
  have r (a : ℂ) (u v : Source) (η q δ : ℝ) : F (a • u+v) η q δ=a*F u η q δ+F v η q δ := by
    simp only [F,TimeSynthesis.product,h.map a u v η q]
    ring
  obtain ⟨w,g⟩ := pass b (mul_nonneg m.size h.size) m.scale e j y r
  rw [transfer_linear] at w
  exact ⟨w,fun u t q => (congrFun (congrFun (g u) t) q).trans (product_time _ _ _ _ _)⟩

theorem share_even (δ : ℝ) : Parity 1 (fun q => share q δ) := by
  constructor <;> intro q <;> simp [share,R]

theorem ratio_even (x δ : ℝ) : Parity 1 (fun q => ratio x q δ) := by
  constructor <;> intro q <;> simp [ratio,R]

theorem constant_even (z : ℂ) : Parity 1 (fun _ => z) :=
  ⟨fun _ => rfl,fun _ => (one_mul _).symm⟩

theorem invert_add (p : Channel σ X K P) (v : Channel τ Y A Q)
    (i : Integrable X) (j : Integrable Y) (u : Source) (t q : ℝ) :
    invert (fun η q => P u η q+Q u η q) t q = invert (P u) t q+invert (Q u) t q :=
  inverse_add ((p.trace i u).int _) ((v.trace j u).int _) _

theorem invert_scale (U : ℝ → ℝ → ℂ) (z : ℂ) (t q : ℝ) :
    invert (fun η q => z*U η q) t q = z*invert U t q :=
  inverse_scale _ _ _

end

end LowHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowHeight.profile_trace
#print axioms MigrationGeometry.Carrier.LowHeight.Channel.add
#print axioms MigrationGeometry.Carrier.LowHeight.Channel.scale
#print axioms MigrationGeometry.Carrier.LowHeight.Channel.sub
#print axioms MigrationGeometry.Carrier.LowHeight.Setting.cost_pos
#print axioms MigrationGeometry.Carrier.LowHeight.pass
#print axioms MigrationGeometry.Carrier.LowHeight.multiply
#print axioms MigrationGeometry.Carrier.LowHeight.share_even
#print axioms MigrationGeometry.Carrier.LowHeight.ratio_even
#print axioms MigrationGeometry.Carrier.LowHeight.invert_add
