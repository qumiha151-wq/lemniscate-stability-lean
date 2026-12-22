import Migration.Carrier.TwoModes.PhysicalDerivatives

/-! # Uniform control of the tapered horizontal displacement and its equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TwoModes

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {N R : ℤ} {A B a b K : ℝ} {H : Tangent}
  (g : Dilation A B a b (rate N)) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {η : ℝ} {M : ℤ → ℝ}

variable {D : JacobiBasis 0} {P : Samples} {x : ℤ → ℤ → E} {C Q : ℝ}

structure Response (H : Tangent) (j : ℕ) (η : ℝ)
    (f : Slot → E) (u : Slot → Paths a b) (v : Slot → E) (C Q : ℝ) : Prop where
  motion : ∀ i, Evolves (u i) (S.into (v i))
  time : ∀ r : ℕ, r ≤ 4 →
    OrderSum (bandSize N) j (jets N r v) ∧ orderNorm (bandSize N) j (jets N r v) ≤ η^r * C
  slope : OrderSum (bandSize N) j ((N:ℂ)⁻¹ • jets N 1 (S.out ∘ u)) ∧
    orderNorm (bandSize N) j ((N:ℂ)⁻¹ • jets N 1 (S.out ∘ u)) ≤ loss * C
  space : ∀ r : ℕ, r ≤ 4 →
    OrderSum (bandSize N) j (jets N (r+2) (S.out ∘ u)) ∧
    orderNorm (bandSize N) j (jets N (r+2) (S.out ∘ u)) ≤ loss * (η^r * C)
  rows : ∃ e : Slot → E, OrderSum (bandSize N) j e ∧ orderNorm (bandSize N) j e ≤ Q ∧
    ∀ i, HasSum (responseEntry g V H f ((rate N:ℂ) • (S.out ∘ u)) i) (v i + e i)

theorem normalized_out (n : 0 < N) (S : Scale a b E) (R : ℤ) (k : ℕ) (y : Slot → Paths a b) :
    (rate N:ℂ) • (S.out ∘ displacement (rate N) R k y) = S.out ∘ cut R k y := by
  rw [displacement_out,displacement,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (rate_pos n).ne')]
  funext i
  rw [cut,Function.comp_apply,Function.comp_apply,cut,map_smul]

end

/-! ## The central response loses only one power of the bandwidth in the residual -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {N R : ℤ} {A B a b K : ℝ} {H : Tangent}
  (g : Dilation A B a b (rate N)) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {η : ℝ} {M : ℤ → ℝ}

variable {D : JacobiBasis 0} {P : Samples} {x : ℤ → ℤ → E} {C Q : ℝ}

theorem make_response [CompleteSpace E]
    (s : Scales N R η) (d : j+4 ≤ k) (e : Majorant k M) (h : Dominates H A B M)
    (a : Solves g V H f y z K) :
    Response g V H j η (cut R k (fun p => get p f))
      (displacement (rate N) R k y) (cut R k z) K (2*mom M k * (k*η) * (‖f‖ + K)) := by
  have b : orderNorm size 2 (S.out ∘ y) ≤ K := (le_add_of_nonneg_left
    (norm_nn (fun i => (size_pos i).le) 0 z)).trans a.bound
  refine ⟨cut_motion a.motion _ _,fun r hr => Solves.time_gain g V s (by omega) a,?_,?_,?_⟩
  · rw [displacement_out]
    obtain ⟨v,w⟩ := low_cost s (show j ≤ k by omega) (show 1+1=2 by decide) a.order
    rw [pow_one] at v w
    exact ⟨v,w.trans (mul_le_mul_of_nonneg_left b loss_pos.le)⟩
  · intro r hr
    rw [displacement_out]
    obtain ⟨v,w⟩ := high_cost s (show j+r ≤ k by omega) a.order
    exact ⟨v,w.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left b (pow_pos s.positive r).le) loss_pos.le)⟩
  obtain ⟨p,q,t⟩ := error_estimate g V s (show j ≤ k by omega) e h a
  rw [normalized_out s.period]
  exact ⟨_,q,t,p⟩

theorem Response.relax {u : Slot → Paths a b} {v x : Slot → E} {W : ℝ}
    (h : Response g V H j η x u v C Q) (d : Q ≤ W) :
    Response g V H j η x u v C W := by
  obtain ⟨e,s,b,r⟩ := h.rows
  exact ⟨h.motion,h.time,h.slope,h.space,e,s,b.trans d,r⟩

end

/-! ## The residual is proportional to the original double-frequency norm -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {N R : ℤ} {A B a b K : ℝ} {H : Tangent}
  (g : Dilation A B a b (rate N)) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {η : ℝ} {M : ℤ → ℝ}

variable {D : JacobiBasis 0} {P : Samples} {x : ℤ → ℤ → E} {C Q : ℝ}

def bill (M : ℤ → ℝ) (k j : ℕ) (P : Samples) (C : ℝ) :=
  2*mom M k * k * (P.cost j + C)

theorem bill_nn (P : Samples) (e : Majorant k M) (h : 0 ≤ C) (j : ℕ) :
    0 ≤ bill M k j P C := by
  have m : 0 ≤ mom M k := tsum_nonneg (fun i => mul_nonneg (pow_pos (wt_pos i) _).le (e.nn i))
  have z := P.cost_nn j
  unfold bill
  positivity

def tapered (R : ℤ) (k : ℕ) (P : Samples) (D : JacobiBasis 0) (x : ℤ → ℤ → E) :=
  cut R k (fun i => get i (P.input D x))

theorem mixed_response [CompleteSpace E]
    (s : Scales N R η) (d : j+4 ≤ k) (e : Majorant k M) (h : Dominates H A B M)
    (w : Mixed wt 0 wt j x)
    (a : Solves g V H (P.input D x) y z (C * mixedNorm wt 0 wt j x)) :
    Response g V H j η (tapered R k P D x) (displacement (rate N) R k y) (cut R k z)
      (C * mixedNorm wt 0 wt j x) (η * bill M k j P C * mixedNorm wt 0 wt j x) := by
  apply Response.relax g V (make_response g V s d e h a)
  have m : 0 ≤ mom M k := tsum_nonneg (fun i => mul_nonneg (pow_pos (wt_pos i) _).le (e.nn i))
  have t := s.positive
  exact (mul_le_mul_of_nonneg_left (add_le_add (P.input_bound D w) le_rfl)
    (show 0 ≤ 2*mom M k * (k*η) by positivity)).trans_eq (by unfold bill; ring)

end

/-! ## One physical horizontal candidate for both time exponents -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {N R : ℤ} {A B a b K : ℝ} {H : Tangent}
  (g : Dilation A B a b (rate N)) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {η : ℝ} {M : ℤ → ℝ}

variable {D : JacobiBasis 0} {P : Samples} {x : ℤ → ℤ → E} {C Q : ℝ}

variable (D : JacobiBasis 0) (P : Samples)

def outC (R : ℤ) (k : ℕ) (x : ℤ → ℤ → Paths a b) :=
  displacement (rate N) R k (cy g L G (P.input D x))

def velC (R : ℤ) (k : ℕ) (x : ℤ → ℤ → Paths a b) :=
  cut R k (cz g L G (P.input D x))

def outI (R : ℤ) (k : ℕ) (x : ℤ → ℤ → Data a b) :=
  displacement (rate N) R k (my g L G (P.input D x))

def velI (R : ℤ) (k : ℕ) (x : ℤ → ℤ → Data a b) :=
  cut R k (mz g L G (P.input D x))

structure Control (R : ℤ) (η : ℝ) (k j : ℕ) (C Q : ℝ) : Prop where
  sup : ∀ {x : ℤ → ℤ → Paths a b}, Mixed wt 0 wt j x →
    Response g (supTimes a b) H j η (tapered R k P D x)
      (outC g L G D P R k x) (velC g L G D P R k x)
      (C * mixedNorm wt 0 wt j x) (η * Q * mixedNorm wt 0 wt j x)
  mass : ∀ {x : ℤ → ℤ → Data a b}, Mixed wt 0 wt j x →
    Response g (massTimes a b) H j η (tapered R k P D x)
      (outI g L G D P R k x) (velI g L G D P R k x)
      (C * mixedNorm wt 0 wt j x) (η * Q * mixedNorm wt 0 wt j x)
  point : ∀ {x : ℤ → ℤ → Data a b}, Mixed wt 0 wt j x → ∀ r : ℕ, r ≤ 4 →
    OrderSum (bandSize N) j (jets N r (outI g L G D P R k x)) ∧
    orderNorm (bandSize N) j (jets N r (outI g L G D P R k x)) ≤
      η^r * (C * mixedNorm wt 0 wt j x)
  common : ∀ {x : ℤ → ℤ → Paths a b}, Mixed wt 0 wt j x →
    outI g L G D P R k (fun m => incl a b ∘ x m) = outC g L G D P R k x ∧
    velI g L G D P R k (fun m => incl a b ∘ x m) = incl a b ∘ velC g L G D P R k x

end

/-! ## Uniform horizontal estimates prior to the last normal projection -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {N R : ℤ} {A B a b K : ℝ} {H : Tangent}
  (g : Dilation A B a b (rate N)) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {η : ℝ} {M : ℤ → ℝ}

variable {D : JacobiBasis 0} {P : Samples} {x : ℤ → ℤ → E} {C Q : ℝ}

variable (D : JacobiBasis 0) (P : Samples)

theorem control (s : Scales N R η) (d : j+4 ≤ k) (e : Majorant k M)
    (h : Dominates H A B M) (q : Joint g L G D P j C) :
    Control g L G D P R η k j C (bill M k j P C) where
  sup r := mixed_response g _ s d e h r (q.sup r)
  mass r := mixed_response g _ s d e h r (q.mass r)
  point a r u := by
    obtain ⟨p,b⟩ := q.point a
    obtain ⟨l,v⟩ := point_gain s (show j+r ≤ k by omega) p
    exact ⟨l,v.trans (mul_le_mul_of_nonneg_left b (pow_pos s.positive _).le)⟩
  common r := by
    obtain ⟨p,b⟩ := q.agree r
    rw [outI,outC,velI,velC,p,b]
    refine ⟨rfl,?_⟩
    funext i
    simp only [cut,Function.comp_apply,map_smul]

theorem horizontal_inverse (H : Tangent) (l : A < B) (d : j+4 ≤ k) :
    ∃ (L : PhaseLinear.Source H A B) (G : Solver H.system A B) (P : Samples) (C Q : ℝ),
      0 ≤ C ∧ 0 ≤ Q ∧ ∀ (D : JacobiBasis 0) {N R η}, Scales N R η → ∀ {a b},
      ∀ g : Dilation A B a b (rate N), Control g L G D P R η k j C Q := by
  obtain ⟨L,G,P,C,r,t⟩ := uniform_inverse H l j
  obtain ⟨M,e,h⟩ := common_majorant H A B k
  refine ⟨L,G,P,C,_,r,bill_nn P e r j,?_⟩
  intro D N R η s a b g
  exact control g L G D P s d e h (t D g)

end

/-! ## Linearity of the displacement and velocity survives all rescalings -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {N R : ℤ} {A B a b K : ℝ} {H : Tangent}
  (g : Dilation A B a b (rate N)) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {η : ℝ} {M : ℤ → ℝ}

variable {D : JacobiBasis 0} {P : Samples} {x : ℤ → ℤ → E} {C Q : ℝ}

variable (D : JacobiBasis 0) (P : Samples)

theorem cut_linear (R : ℤ) (k : ℕ) (w q : Slot → E) (z : ℂ) :
    cut R k (z • w + q) = z • cut R k w + cut R k q := by
  funext i
  simp only [cut,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ z]

theorem displacement_linear (σ : ℝ) (R : ℤ) (k : ℕ) (w q : Slot → E) (z : ℂ) :
    displacement σ R k (z • w + q) =
      z • displacement σ R k w + displacement σ R k q := by
  rw [displacement,cut_linear,smul_add,smul_comm _ z]
  rfl

theorem linear_sup {u v : ℤ → ℤ → Paths a b}
    (r : Mixed wt 0 wt j u) (s : Mixed wt 0 wt j v) (z : ℂ) :
    outC g L G D P R k (z • u + v) =
      z • outC g L G D P R k u + outC g L G D P R k v ∧
    velC g L G D P R k (z • u + v) =
      z • velC g L G D P R k u + velC g L G D P R k v := by
  obtain ⟨a,b⟩ := sup_linear g L G D P r s z
  rw [outC,velC,a,b,displacement_linear,cut_linear]
  exact ⟨rfl,rfl⟩

theorem linear_mass {u v : ℤ → ℤ → Data a b}
    (r : Mixed wt 0 wt j u) (s : Mixed wt 0 wt j v) (z : ℂ) :
    outI g L G D P R k (z • u + v) =
      z • outI g L G D P R k u + outI g L G D P R k v ∧
    velI g L G D P R k (z • u + v) =
      z • velI g L G D P R k u + velI g L G D P R k v := by
  obtain ⟨a,b⟩ := mass_linear g L G D P r s z
  rw [outI,velI,a,b,displacement_linear,cut_linear]
  exact ⟨rfl,rfl⟩

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.normalized_out
#print axioms MigrationGeometry.Carrier.TwoModes.make_response
#print axioms MigrationGeometry.Carrier.TwoModes.Response.relax
#print axioms MigrationGeometry.Carrier.TwoModes.mixed_response
#print axioms MigrationGeometry.Carrier.TwoModes.outC
#print axioms MigrationGeometry.Carrier.TwoModes.outI
#print axioms MigrationGeometry.Carrier.TwoModes.control
#print axioms MigrationGeometry.Carrier.TwoModes.horizontal_inverse
#print axioms MigrationGeometry.Carrier.TwoModes.linear_sup
#print axioms MigrationGeometry.Carrier.TwoModes.linear_mass
