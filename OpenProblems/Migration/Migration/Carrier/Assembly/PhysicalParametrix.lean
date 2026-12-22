import Migration.Carrier.Assembly.AllFrequencies

/-! # A common approximate right inverse of the principal operator in all frequencies -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Assembly

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

structure Output (a b : ℝ) (E : Type*) where
  y : (ℤ → E) → Macro.Slot → Paths a b
  z : (ℤ → E) → Macro.Slot → E
  U : (ℤ → E) → ℤ → Paths a b
  u : (ℤ → E) → ℤ → E

def Output.Linear (F : Output a b E) (N : ℤ) (j : ℕ) : Prop :=
  ∀ {f w : ℤ → E}, OrderSum (weight N) j f → OrderSum (weight N) j w → ∀ r : ℂ,
    F.y (r • f + w) = r • F.y f + F.y w ∧ F.z (r • f + w) = r • F.z f + F.z w ∧
    F.U (r • f + w) = r • F.U f + F.U w ∧ F.u (r • f + w) = r • F.u f + F.u w

def Output.Common (F : Output a b (Paths a b)) (G : Output a b (Data a b)) (N : ℤ) (j : ℕ) :=
  ∀ {f : ℤ → Paths a b}, OrderSum (weight N) j f →
    F.y f = G.y (incl a b ∘ f) ∧ incl a b ∘ F.z f = G.z (incl a b ∘ f) ∧
    F.U f = G.U (incl a b ∘ f) ∧ incl a b ∘ F.u f = G.u (incl a b ∘ f)

def Output.Peak (F : Output a b (Data a b)) (N : ℤ) (j : ℕ) (η C L : ℝ) :=
  ∀ {f : ℤ → Data a b}, OrderSum (weight N) j f →
    (∀ r : ℕ, r ≤ 4 → OrderSum (bandSize N) j (jets N r (F.y f)) ∧
      orderNorm (bandSize N) j (jets N r (F.y f)) ≤ η ^ r * (C * orderNorm (weight N) j f)) ∧
    orderNorm (weight N) j (F.U f) ≤ L * orderNorm (weight N) j f

def Bounds (F : Output a b E) (j : ℕ) (η C L Q : ℝ) :=
  ∀ {f : ℤ → E}, OrderSum (weight N) j f →
    Estimate T g c j η f (F.y f) (F.z f) (F.U f) (F.u f) C L Q

structure Joint (F : Output a b (Paths a b)) (G : Output a b (Data a b))
    (j : ℕ) (η C L Q J : ℝ) : Prop where
  sup : Bounds (supTimes a b) g c F j η C L Q
  mass : Bounds (massTimes a b) g c G j η C L Q
  peak : G.Peak N j η C J
  common : F.Common G N j
  linear₁ : F.Linear N j
  linear₂ : G.Linear N j

end

/-! ## An explicit full answer for each choice of time norm -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

variable (D : JacobiBasis 0) (F : Bases N η)
  (P : Samples) (M : PhaseLinear.Source H A B) (G : MovingFrame.Solver H.system A B)

def sumY (S : Scale a b E) (R : ℤ) (k : ℕ) (f : ℤ → E) :=
  Center.response c g.clock D S N R k (input N R η k f) + answer c g.clock F S f

def sumZ (S : Scale a b E) (R : ℤ) (k : ℕ) (f : ℤ → E) :=
  Center.velocity c g.clock D S N R k (input N R η k f) + rateAnswer c g.clock F S f

def uniform (R : ℤ) (k : ℕ) : Output a b (Paths a b) where
  y f := outC g M G D P R k (input N R η k f)
  z f := velC g M G D P R k (input N R η k f)
  U := sumY g c D F (supScale a b) R k
  u := sumZ g c D F (supScale a b) R k

def integral (R : ℤ) (k : ℕ) : Output a b (Data a b) where
  y f := outI g M G D P R k (input N R η k f)
  z f := velI g M G D P R k (input N R η k f)
  U := sumY g c D F (massScale a b) R k
  u := sumZ g c D F (massScale a b) R k

omit [CompleteSpace E] in
theorem linear_sum (S : Scale a b E) (s : Scales N R η)
    (m : Center.Linear c g.clock D S N R k j) (l : HighLinear c g.clock F S j)
    (t : OrderSum (weight N) j f) (r : OrderSum (weight N) j w) (p : ℂ) :
    sumY g c D F S R k (p • f + w) = p • sumY g c D F S R k f + sumY g c D F S R k w ∧
    sumZ g c D F S R k (p • f + w) = p • sumZ g c D F S R k f + sumZ g c D F S R k w := by
  obtain ⟨e,h⟩ := m (input_bound s t k).1 (input_bound s r k).1 p
  obtain ⟨e',h'⟩ := l t r p
  unfold sumY sumZ
  simp only [input_linear,e,h,e',h']
  constructor <;> funext i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_add]
  · ext t
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_add]
    exact add_add_add_comm ..
  · exact add_add_add_comm ..

end

/-! ## Agreement, linearity and time supremum from integrated forcing -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

variable (D : JacobiBasis 0) (F : Bases N η)
  (P : Samples) (M : PhaseLinear.Source H A B) (G : MovingFrame.Solver H.system A B)

variable (h : Central g M G c D P R η k j W) (l : HighPair c g.clock F j L Q J)
include h l

theorem common :
    (uniform g c D F P M G R k).Common (integral g c D F P M G R k) N j := by
  intro f t
  have s := (input_bound h.scales t k).1
  obtain ⟨v,z⟩ := h.plane.common s
  obtain ⟨w,u⟩ := h.micro.common s
  obtain ⟨w',u'⟩ := l.common t
  dsimp only [uniform,integral,sumY,sumZ]
  rw [input_map,v,z,w,w']
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [← u,← u']
  funext i
  simp only [Function.comp_apply,Pi.add_apply,map_add]

theorem uniform_linear :
    (uniform g c D F P M G R k).Linear N j := by
  intro f w t r p
  obtain ⟨x,y⟩ := linear_sup g M G D P (R:=R) (k:=k)
    (input_bound h.scales t k).1 (input_bound h.scales r k).1 p
  refine ⟨?_,?_,linear_sum g c D F _ h.scales h.micro.linear₂ l.linear₂ t r p⟩
  · dsimp only [uniform]
    rw [input_linear,x]
  dsimp only [uniform]
  rw [input_linear,y]

theorem integral_linear :
    (integral g c D F P M G R k).Linear N j := by
  intro f w t r p
  obtain ⟨x,y⟩ := linear_mass g M G D P (R:=R) (k:=k)
    (input_bound h.scales t k).1 (input_bound h.scales r k).1 p
  refine ⟨?_,?_,linear_sum g c D F _ h.scales h.micro.linear₁ l.linear₁ t r p⟩
  · dsimp only [integral]
    rw [input_linear,x]
  dsimp only [integral]
  rw [input_linear,y]

theorem peak :
    (integral g c D F P M G R k).Peak N j η (W.plane * factor k j) (W.peak * factor k j + J) := by
  intro f t
  have s := (input_bound h.scales t k).1
  constructor
  · intro r p
    obtain ⟨a,b⟩ := h.plane.point s r p
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_left (scale_bound h.scales t W.plane_nn k)
      (pow_nonneg h.scales.positive.le r))⟩
  rw [add_mul]
  exact (order_add (long_weight N) (h.micro.mass s).continuous (l.mass t).continuous).2.trans
    (add_le_add ((h.micro.point s).trans (scale_bound h.scales t W.peak_nn k)) (l.point t))

end

/-! ## Uniform order of choices for the full principal operator -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

variable (D : JacobiBasis 0) (F : Bases N η)
  (P : Samples) (M : PhaseLinear.Source H A B) (G : MovingFrame.Solver H.system A B)

variable (h : Central g M G c D P R η k j W) (l : HighPair c g.clock F j L Q J)
include h l

theorem joint :
    Joint g c (uniform g c D F P M G R k) (integral g c D F P M G R k) j η
      (W.plane * factor k j) (W.micro * factor k j + L)
      (η * (W.total * factor k j) + (N:ℝ)⁻¹ * Q) (W.peak * factor k j + J) where
  sup t := estimate _ g c h.scales t W.plane_nn W.micro_nn W.total_nn
    (h.plane.sup (input_bound h.scales t k).1) (h.sup (input_bound h.scales t k).1)
    (h.micro.sup (input_bound h.scales t k).1) (l.sup t)
  mass t := estimate _ g c h.scales t W.plane_nn W.micro_nn W.total_nn
    (h.plane.mass (input_bound h.scales t k).1) (h.mass (input_bound h.scales t k).1)
    (h.micro.mass (input_bound h.scales t k).1) (l.mass t)
  peak := peak g c D F P M G h l
  common := common g c D F P M G h l
  linear₁ := uniform_linear g c D F P M G h l
  linear₂ := integral_linear g c D F P M G h l

omit h l in
theorem parametrix (p : A < B) (j : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1/2 →
      ∃ L Q J : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ J ∧
      ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b} (g : Dilation A B a b (TwoModes.rate N)),
      ∃ F G, Joint g c F G j η C L (η * K + (N:ℝ)⁻¹ * Q) J := by
  obtain ⟨M,G,P,W,t⟩ := central_inverse (j := j) (k := j+4) c p le_rfl
  obtain ⟨D⟩ := jacobi_basis (ξ:=0) (by simp)
  have e := (factor_pos (j+4) j).le
  refine ⟨_,_,mul_nonneg W.plane_nn e,mul_nonneg W.total_nn e,?_⟩
  intro η v u
  obtain ⟨L,Q,J,a₁,a₂,a₃,r⟩ := high_inverse c v j
  refine ⟨_,_,_,add_nonneg (mul_nonneg W.micro_nn e) a₁,a₂,add_nonneg (mul_nonneg W.peak_nn e) a₃,?_⟩
  filter_upwards [scales_eventually v u] with N s
  refine ⟨s.period,?_⟩
  intro a b g
  exact ⟨_,_,joint g c D _ P M G (t D s g) (r s.period g.clock)⟩

end

end Assembly

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Assembly.linear_sum
#print axioms MigrationGeometry.Carrier.Assembly.common
#print axioms MigrationGeometry.Carrier.Assembly.uniform_linear
#print axioms MigrationGeometry.Carrier.Assembly.integral_linear
#print axioms MigrationGeometry.Carrier.Assembly.peak
#print axioms MigrationGeometry.Carrier.Assembly.joint
#print axioms MigrationGeometry.Carrier.Assembly.parametrix
