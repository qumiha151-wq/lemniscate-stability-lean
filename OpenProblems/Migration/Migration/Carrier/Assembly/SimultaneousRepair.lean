import Migration.Carrier.Assembly.ForcingRepair

/-! # Repair, stability and order of choices for two time norms -/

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

variable {D R₀ : (ℤ → E) → ℤ → E} {F : Output a b E}
  {y : Macro.Slot → Paths a b} {z : Macro.Slot → E}

omit [CompleteSpace E] in
theorem Planar.mono {S : Scale a b E} (t : Planar N S j η y z C) (p : 0 ≤ η) (l : C ≤ L) :
    Planar N S j η y z L where
  motion := t.motion
  time r a := ⟨(t.time r a).1,(t.time r a).2.trans
    (mul_le_mul_of_nonneg_left l (pow_nonneg p _))⟩
  slope := ⟨t.slope.1,t.slope.2.trans (mul_le_mul_of_nonneg_left l loss_pos.le)⟩
  space r a := ⟨(t.space r a).1,(t.space r a).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (pow_nonneg p _)) loss_pos.le)⟩

def Output.adjust (F : Output a b E) (R₀ : (ℤ → E) → ℤ → E) : Output a b E where
  y := F.y ∘ R₀
  z := F.z ∘ R₀
  U := F.U ∘ R₀
  u := F.u ∘ R₀

omit [CompleteSpace E] in
theorem Output.adjust_linear (t : F.Linear N j) (r : Repair (weight N) j D R₀) :
    (F.adjust R₀).Linear N j := by
  intro f w a₁ a₂ v
  dsimp only [adjust,Function.comp_apply]
  rw [r.linear a₁ a₂]
  exact t (r.sum a₁) (r.sum a₂) v

abbrev Law (a b : ℝ) (E : Type*) :=
  (Macro.Slot → Paths a b) → (Macro.Slot → E) → (ℤ → Paths a b) → (ℤ → E) → ℤ → E

def Output.applyLaw (F : Output a b E) (P : Law a b E) (f : ℤ → E) :=
  P (F.y f) (F.z f) (F.U f) (F.u f)

def Exact (N : ℤ) (S : Scale a b E) (P : Law a b E) (F : Output a b E) (j : ℕ) (η C L : ℝ) :=
  ∀ {f : ℤ → E}, OrderSum (weight N) j f →
    Planar N S j η (F.y f) (F.z f) (C * orderNorm (weight N) j f) ∧
    Vertical N S j (F.U f) (F.u f) (L * orderNorm (weight N) j f) ∧
    F.applyLaw P f = f

omit [CompleteSpace E] in
theorem Repair.twice (r : Repair (weight N) j D R₀) (h : 0 ≤ C) (t : OrderSum (weight N) j f) :
    C * orderNorm (weight N) j (R₀ f) ≤ 2*C * orderNorm (weight N) j f := by
  rw [mul_comm 2 C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.bound t) h

omit [CompleteSpace E] in
theorem exact_adjustment {P : Law a b E} (p : 0 ≤ η) (v : 0 ≤ C) (l : 0 ≤ L)
    (u : Bounds T g c F j η C L Q) (r : Repair (weight N) j (F.applyLaw P) R₀) :
    Exact N S P (F.adjust R₀) j η (2*C) (2*L) := by
  intro f t
  have y := u (r.sum t)
  exact ⟨y.plane.mono p (r.twice v t),y.micro.mono (r.twice l t),r.right t⟩

end

/-! ## An exact common inverse for any added terms with a small total defect -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

variable {F : Output a b (Paths a b)} {G : Output a b (Data a b)}
  {P : Law a b (Paths a b)} {M : Law a b (Data a b)}
  {X : (ℤ → Paths a b) → ℤ → Paths a b} {Y : (ℤ → Data a b) → ℤ → Data a b}

structure Inverse (N : ℤ) (P : Law a b (Paths a b)) (M : Law a b (Data a b))
    (F : Output a b (Paths a b)) (G : Output a b (Data a b)) (j : ℕ) (η C L J : ℝ) : Prop where
  sup : Exact N (supScale a b) P F j η C L
  mass : Exact N (massScale a b) M G j η C L
  peak : G.Peak N j η C J
  common : F.Common G N j
  linear₁ : F.Linear N j
  linear₂ : G.Linear N j

theorem Output.adjust_peak (p : 0 ≤ η) (v : 0 ≤ C) (l : 0 ≤ J)
    (u : G.Peak N j η C J) (r : Repair (weight N) j (G.applyLaw M) Y) :
    (G.adjust Y).Peak N j η (2*C) (2*J) := by
  intro f t
  obtain ⟨a₁,a₂⟩ := u (r.sum t)
  refine ⟨?_,a₂.trans (r.twice l t)⟩
  intro i b
  exact ⟨(a₁ i b).1,(a₁ i b).2.trans
    (mul_le_mul_of_nonneg_left (r.twice v t) (pow_nonneg p _))⟩

theorem Output.adjust_common (u : F.Common G N j)
    (r : Repair (weight N) j (F.applyLaw P) X)
    (s : Intertwines (weight N) j (incl a b) X Y) :
    (F.adjust X).Common (G.adjust Y) N j := by
  intro f t
  dsimp only [adjust,Function.comp_apply]
  rw [← s t]
  exact u (r.sum t)

theorem Joint.repair (u : Joint g c F G j η C L Q J)
    (p : 0 ≤ η) (v : 0 ≤ C) (l : 0 ≤ L) (r : 0 ≤ J)
    (s : Near (weight N) j (F.applyLaw P)) (t : Near (weight N) j (G.applyLaw M))
    (z : Intertwines (weight N) j (incl a b) (F.applyLaw P) (G.applyLaw M)) :
    ∃ F' G', Inverse N P M F' G' j η (2*C) (2*L) (2*J) := by
  obtain ⟨X,x⟩ := s.repair (long_weight N)
  obtain ⟨Y,y⟩ := t.repair (long_weight N)
  refine ⟨F.adjust X,G.adjust Y,exact_adjustment _ g c p v l u.sup x,
    exact_adjustment _ g c p v l u.mass y,Output.adjust_peak p v r u.peak y,
    Output.adjust_common u.common x (x.agree (long_weight N) y z),
    Output.adjust_linear u.linear₁ x,Output.adjust_linear u.linear₂ y⟩

end

/-! ## Choose the width once, leaving room for lower order terms -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

def extraCost (D η C L : ℝ) (N : ℤ) := D * (η * C + (N:ℝ)⁻¹ * (C+L))

theorem small_width (K D C : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ Q L : ℝ, ∀ᶠ N : ℤ in atTop,
      η * K + (N:ℝ)⁻¹ * Q + extraCost D η C L N ≤ 1/2 := by
  obtain ⟨v,u,l⟩ := exists_pos_mul_lt (show (0:ℝ) < 1/2 by norm_num) (|K+D*C|+1)
  have r : K + D*C ≤ |K + D*C|+1 := by linarith [le_abs_self (K+D*C)]
  refine ⟨v,u,?_,?_⟩
  · nlinarith [abs_nonneg (K+D*C)]
  intro Q L
  have p : v * K + D * (v*C) < 1/2 := by nlinarith [mul_le_mul_of_nonneg_right r u.le]
  have t : Tendsto (fun N : ℤ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
  have b := ((t.mul_const Q).const_add (v*K)).add
    (((t.mul_const (C+L)).const_add (v*C)).const_mul D)
  simp only [zero_mul,add_zero] at b
  exact (b.eventually_lt_const p).mono fun _ z => z.le

theorem prepared (p : A < B) (j : ℕ) (D : ℝ) :
    ∃ η C L J : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b} (g : Dilation A B a b (TwoModes.rate N)),
    ∃ F G Q, Joint g c F G j η C L Q J ∧ Q + extraCost D η C L N ≤ 1/2 := by
  obtain ⟨C,K,h,_,u⟩ := parametrix c p j
  obtain ⟨η,v,l,k⟩ := small_width K D C
  obtain ⟨L,Q,J,s,_,m,r⟩ := u v l
  refine ⟨η,C,L,J,v,l,h,s,m,?_⟩
  filter_upwards [r,k Q L] with N a₁ a₂
  refine ⟨a₁.1,?_⟩
  intro a b g
  obtain ⟨F,G,q⟩ := a₁.2 g
  exact ⟨F,G,_,q,a₂⟩

end

/-! ## The exact criterion required of the remaining part of the differential -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

variable {D R₀ : (ℤ → E) → ℤ → E} {F : Output a b E}
  {y : Macro.Slot → Paths a b} {z : Macro.Slot → E}

def principal : Law a b E := fun y z U u => horizontal g T H y z + lhs c g.clock T N U u

def Small (P : Law a b E) (F : Output a b E) (j : ℕ) (η C L M : ℝ) : Prop :=
  ∀ {f : ℤ → E}, OrderSum (weight N) j f →
    OrderSum (weight N) j (F.applyLaw P f - F.applyLaw (principal T g c) f) ∧
    orderNorm (weight N) j (F.applyLaw P f - F.applyLaw (principal T g c) f) ≤
      extraCost M η C L N * orderNorm (weight N) j f

omit [CompleteSpace E] in
theorem near_of_small {P : Law a b E} {M : ℝ} (u : Bounds T g c F j η C L Q)
    (l : SequenceLinear (weight N) j (F.applyLaw P))
    (s : Small T g c P F j η C L M) (v : Q + extraCost M η C L N ≤ 1/2) :
    Near (weight N) j (F.applyLaw P) := by
  refine ⟨l,?_⟩
  intro f t
  have e : OrderSum (weight N) j (F.applyLaw (principal T g c) f - f) := (u t).error.1
  obtain ⟨r,b⟩ := Center.order_add (long_weight N) (s t).1 e
  rw [sub_add_sub_cancel] at r b
  refine ⟨r,b.trans ((add_le_add (s t).2 (u t).error.2).trans ?_)⟩
  rw [← add_mul,add_comm]
  exact mul_le_mul_of_nonneg_right v (norm_nn (long_weight N).nn _ _)

end

end Assembly

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Assembly.Output.adjust_linear
#print axioms MigrationGeometry.Carrier.Assembly.exact_adjustment
#print axioms MigrationGeometry.Carrier.Assembly.Joint.repair
#print axioms MigrationGeometry.Carrier.Assembly.small_width
#print axioms MigrationGeometry.Carrier.Assembly.prepared
#print axioms MigrationGeometry.Carrier.Assembly.near_of_small
