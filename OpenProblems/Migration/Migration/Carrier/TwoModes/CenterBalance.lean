import Migration.Carrier.TwoModes.ScalarReadout

/-! # A common scalar residual for both summands of the central strip -/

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

variable (D : JacobiBasis 0) (P : Samples)

variable [CompleteSpace E]

theorem tapered_bound (s : Scales N R η) (d : j ≤ k) (t : Mixed wt 0 wt j x) :
    OrderSum (bandSize N) j (tapered R k P D x) ∧
    orderNorm (bandSize N) j (tapered R k P D x) ≤ P.cost j * mixedNorm wt 0 wt j x := by
  obtain ⟨w,u⟩ := read_plain (P.input D x)
  obtain ⟨v,c⟩ := cut_norm s d w
  exact ⟨v,c.trans (u.trans_le (P.input_bound D t))⟩

theorem split_taper (R : ℤ) (k : ℕ) (t : Mixed wt 0 wt j x) (m l : ℤ) :
    normalLift (tapered R k P D x) m l + scale (taper R k) (Frozen.project D x) m l =
      scale (taper R k) x m l := by
  simp only [normalLift,tapered,cut,scale,Pi.smul_apply,
    smul_comm (X l) (taper R k m:ℂ),smul_comm (Y l) (taper R k m:ℂ),← smul_add]
  exact congrArg ((taper R k m:ℂ) • ·) (P.complete D t m l)

theorem split_output (s : Scales N R η) (d : j ≤ k)
    (t : Mixed wt 0 wt j x) :
    normalOut N (tapered R k P D x) + down N R k (Frozen.project D x) = down N R k x := by
  have p := (normal_bound (tapered_bound D P s d t).1).1
  have q := (scaled_norm s d (project_norm D t).1).1
  funext i
  symm
  apply HasSum.tsum_eq
  apply ((folded_sum p i).add (folded_sum q i)).congr_fun
  intro l
  exact (split_taper D P R k t _ _).symm

end

/-! ## A scalar residual for the translated part of the physical operator -/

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

variable {w v p : Slot → E}

variable [CompleteSpace E]

def horizontal (H : Tangent) (u : Slot → Paths a b) (v : Slot → E) :=
  normalOut N (readPlane g V H ((rate N:ℂ) • (S.out ∘ u)) v)

def normalPrice (M : ℤ → ℝ) (j : ℕ) := normalCost j * (2*mom M j)

theorem normalPrice_nn (q : Majorant j M) : 0 ≤ normalPrice M j :=
  mul_nonneg (normal_nn _) (mul_nonneg (by norm_num) q.nonneg)

theorem Response.normal_error (n : 0 < N) (r : Reciprocal g V H)
    (q : Majorant j M) (m : Envelope H.divide.mat A B M)
    (t : OrderSum (bandSize N) j p) (a : Response g V H j η p y v C Q) :
    OrderSum (weight N) j (horizontal g V H y v - normalOut N p) ∧
    orderNorm (weight N) j (horizontal g V H y v - normalOut N p) ≤
      normalPrice M j * Q := by
  obtain ⟨e,s,b,h⟩ := a.rows
  obtain ⟨_,u,w⟩ := product_bound g V n m q s
  obtain ⟨l,c⟩ := normal_out n u
  rw [horizontal,plane_error g V n r t s h,normal_sub t u,sub_right_comm,sub_self,zero_sub]
  have z : ∀ x : ℤ → E, orderNorm (weight N) j (-x) = orderNorm (weight N) j x :=
    fun _ => by simp [orderNorm]
  rw [z]
  refine ⟨by simpa only [OrderSum,Pi.neg_apply,norm_neg] using l,c.trans ?_⟩
  rw [normalPrice,mul_assoc]
  exact mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left b
    (mul_nonneg (by norm_num) q.nonneg))) (normal_nn _)

end

/-! ## The central error on the full rescaled source -/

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

variable {w v p : Slot → E}

variable [CompleteSpace E]

variable {d₀ : ℝ} (c : Rate H.c A B d₀)
  {Y₀ : ℤ → Paths a b} {Z₀ : ℤ → E} {C' Q' : ℝ}

def Balanced (j : ℕ) (x : ℤ → E) (y : Slot → Paths a b) (v : Slot → E)
    (Y₀ : ℤ → Paths a b) (Z₀ : ℤ → E) (W : ℝ) :=
  OrderSum (weight N) j (horizontal g V H y v + lhs c g.clock V N Y₀ Z₀ - x) ∧
  orderNorm (weight N) j (horizontal g V H y v + lhs c g.clock V N Y₀ Z₀ - x) ≤ W

theorem central_error (s : Scales N R η) (h : j ≤ k) (r : Reciprocal g V H)
    (q : Majorant j M) (m : Envelope H.divide.mat A B M) (t : Mixed wt 0 wt j x)
    (u : Response g V H j η (tapered R k P D x) y v (C * mixedNorm wt 0 wt j x)
      (η * Q * mixedNorm wt 0 wt j x))
    (w : Approx c g.clock V N j (down N R k (Frozen.project D x)) Y₀ Z₀
      (C' * mixedNorm wt 0 wt j x) (η * Q' * mixedNorm wt 0 wt j x)) :
    Balanced g V c j (down N R k x) y v Y₀ Z₀
      (η * (normalPrice M j * Q + Q') * mixedNorm wt 0 wt j x) := by
  obtain ⟨p,b⟩ := Response.normal_error g V s.period r q m (tapered_bound D P s h t).1 u
  obtain ⟨a,l⟩ := order_add (long_weight N) p w.residual
  unfold Balanced
  rw [← split_output D P s h t,add_sub_add_comm]
  exact ⟨a,l.trans ((add_le_add b w.small).trans_eq (by ring))⟩

end

/-! ## One choice for both time norms and all central strips -/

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

variable {w v p : Slot → E}

variable [CompleteSpace E]

variable {d₀ : ℝ} (c : Rate H.c A B d₀)
  {Y₀ : ℤ → Paths a b} {Z₀ : ℤ → E} {C' Q' : ℝ}

structure Budget where
  plane : ℝ
  cost : ℝ
  micro : ℝ
  slip : ℝ
  peak : ℝ
  total : ℝ
  plane_nn : 0 ≤ plane
  micro_nn : 0 ≤ micro
  peak_nn : 0 ≤ peak
  total_nn : 0 ≤ total

structure Central (D : JacobiBasis 0) (P : Samples) (R : ℤ) (η : ℝ) (k j : ℕ)
    (W : Budget) : Prop where
  scales : Scales N R η
  depth : j + 4 ≤ k
  plane : Control g L G D P R η k j W.plane W.cost
  micro : Center.Pair c g.clock D N R η k j W.micro W.slip W.peak
  sup : ∀ {x : ℤ → ℤ → Paths a b}, Mixed wt 0 wt j x →
    Balanced g (supTimes a b) c j (down N R k x) (outC g L G D P R k x)
      (velC g L G D P R k x) (Center.response c g.clock D (supScale a b) N R k x)
      (velocity c g.clock D (supScale a b) N R k x) (η * W.total * mixedNorm wt 0 wt j x)
  mass : ∀ {x : ℤ → ℤ → Data a b}, Mixed wt 0 wt j x →
    Balanced g (massTimes a b) c j (down N R k x) (outI g L G D P R k x)
      (velI g L G D P R k x) (Center.response c g.clock D (massScale a b) N R k x)
      (velocity c g.clock D (massScale a b) N R k x) (η * W.total * mixedNorm wt 0 wt j x)

theorem central_inverse (l : A < B) (d : j + 4 ≤ k) :
    ∃ (L : PhaseLinear.Source H A B) (G : Solver H.system A B) (P : Samples) (W : Budget),
      ∀ (D : JacobiBasis 0) {N R η}, Scales N R η →
      ∀ {a b} (g : Dilation A B a b (rate N)), Central g L G c D P R η k j W := by
  obtain ⟨L,G,P,C,Q,h₁,h₂,u⟩ := horizontal_inverse H l d
  obtain ⟨C',Q',K,h₃,h₄,h₅,w⟩ := center_inverse c d
  obtain ⟨M,q,m⟩ := four_entries H.divide.mat A B j
  refine ⟨L,G,P,⟨C,Q,C',Q',K,normalPrice M j * Q + Q',h₁,h₃,h₅,
    add_nonneg (mul_nonneg (normalPrice_nn q) h₂) h₄⟩,?_⟩
  intro D N R η s a b g
  have r := u D s g
  have z := w s D g.clock
  refine ⟨s,d,r,z,?_,?_⟩
  · intro x t
    exact central_error g _ c s (show j ≤ k by omega) (path_cancel g H) q m t (r.sup t) (z.sup t)
  · intro x t
    exact central_error g _ c s (show j ≤ k by omega) (mass_cancel g H) q m t (r.mass t) (z.mass t)

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.tapered_bound
#print axioms MigrationGeometry.Carrier.TwoModes.split_taper
#print axioms MigrationGeometry.Carrier.TwoModes.split_output
#print axioms MigrationGeometry.Carrier.TwoModes.Response.normal_error
#print axioms MigrationGeometry.Carrier.TwoModes.normalPrice_nn
#print axioms MigrationGeometry.Carrier.TwoModes.central_error
#print axioms MigrationGeometry.Carrier.TwoModes.central_inverse
