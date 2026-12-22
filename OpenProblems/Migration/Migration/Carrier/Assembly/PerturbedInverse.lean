import Migration.Carrier.Assembly.HorizontalLaw

/-! # A common exact right inverse uniform over controlled lower order terms -/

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

open Macro
variable {y y' : Slot → Paths a b} {z z' : Slot → E} {x x' : Slot → E}

variable {Y₀ : Slot → Paths a b} {U V : ℤ → Paths a b}

variable {u v : ℤ → E}

theorem physical_linear (n : 0 < N) (h : OrderSum (weight N) (j+4) f)
    (t : OrderSum (weight N) (j+4) w) (r : ℂ) :
    physical N (r • f + w) = r • physical N f + physical N w := by
  funext i
  apply HasSum.tsum_eq
  apply ((((physical_bound n h).1 i).const_smul r).add ((physical_bound n t).1 i)).congr_fun
  intro p
  simp only [Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ r]

theorem times_linear (n : 0 < N) (h : OrderSum (weight N) j f)
    (t : OrderSum (weight N) j w) (r : ℂ) :
    times c g.clock T (r • f + w) = r • times c g.clock T f + times c g.clock T w := by
  funext i
  apply HasSum.tsum_eq
  apply ((((times_bound c g.clock T n h).1 i).const_smul r).add
    ((times_bound c g.clock T n t).1 i)).congr_fun
  intro p
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul]

theorem vertical_linear (n : 0 < N) (h : Vertical N S j U u C)
    (t : Vertical N S j V v K) (r : ℂ) :
    lhs c g.clock T N (r • U + V) (r • u + v) =
      r • lhs c g.clock T N U u + lhs c g.clock T N V v := by
  have e : S.out ∘ (r • U + V) = r • (S.out ∘ U) + S.out ∘ V := by
    funext i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_smul,map_add]
  unfold lhs
  rw [e,physical_linear n h.space t.space,
    times_linear T g c n (physical_bound n h.space).2.1 (physical_bound n t.space).2.1,
    smul_add,add_add_add_comm]

end

/-! ## The Jacobi law commutes with the continuous path inclusion -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {C K L Q J : ℝ} {W : Budget}

open Macro
variable {y y' : Slot → Paths a b} {z z' : Slot → E} {x x' : Slot → E}

variable {Y₀ : Slot → Paths a b} {U V : ℤ → Paths a b}

variable {u v : ℤ → E}

omit [CompleteSpace E] in
theorem physical_map (n : 0 < N) (S : Scale a b E) (t : OrderSum (weight N) (j+4) U) :
    S.out ∘ physical N U = physical N (S.out ∘ U) := by
  funext i
  symm
  apply HasSum.tsum_eq
  apply (S.out.hasSum ((physical_bound n t).1 i)).congr_fun
  intro p
  simp only [map_smul,Function.comp_apply]

omit [CompleteSpace E] in
theorem times_map (n : 0 < N) (t : OrderSum (weight N) j U) :
    S.out ∘ times c g.clock (supTimes a b) U = times c g.clock T (S.out ∘ U) := by
  funext i
  symm
  apply HasSum.tsum_eq
  apply (S.out.hasSum ((times_bound c g.clock (supTimes a b) n t).1 i)).congr_fun
  intro p
  exact T.out _ _

omit [CompleteSpace E] in
theorem vertical_map (n : 0 < N) (t : Vertical N (supScale a b) j U V C) :
    S.out ∘ lhs c g.clock (supTimes a b) N U V = lhs c g.clock T N U (S.out ∘ V) := by
  have h : OrderSum (weight N) (j+4) U := t.space
  have m := times_map T g c n (physical_bound n h).2.1
  rw [physical_map n S h] at m
  unfold lhs
  rw [← m]
  funext i
  rw [Function.comp_apply,Pi.add_apply,map_add]
  rfl

end

/-! ## The sum of the two principal terms is a compatible linear operator -/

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

theorem principal_linear {O : Output a b E} (n : 0 < N) (l : O.Linear N j)
    (u : Bounds T g c O j η C L Q) :
    SequenceLinear (weight N) j (O.applyLaw (principal T g c)) := by
  intro f w h t r
  obtain ⟨e₁,e₂,e₃,e₄⟩ := l h t r
  simp only [Output.applyLaw,principal,e₁,e₂,e₃,e₄]
  rw [horizontal_linear T g n H (u h).plane (u t).plane r,
    vertical_linear T g c n (u h).micro (u t).micro r,smul_add,add_add_add_comm]

theorem principal_common (n : 0 < N) (u : Joint g c F G j η C L Q J) :
    Intertwines (weight N) j (incl a b) (F.applyLaw (principal (supTimes a b) g c))
      (G.applyLaw (principal (massTimes a b) g c)) := by
  intro f t
  obtain ⟨h,l,v,z⟩ := u.common t
  have e₁ := horizontal_map (massTimes a b) g n H (u.sup t).plane
  have e₂ := vertical_map (massTimes a b) g c n (u.sup t).micro
  dsimp only [Output.applyLaw,principal]
  rw [← h,← l,← v,← z]
  have q : (massScale a b).out = incl a b := rfl
  rw [q] at e₁ e₂
  rw [← e₁,← e₂]
  funext i
  simp only [Function.comp_apply,Pi.add_apply,map_add]

end

/-! ## A sufficient condition on the lower terms in physical norms -/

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

variable {D : ℝ}

structure Lower (N : ℤ) (S : Scale a b E) (P : Law a b E) (j : ℕ) (η D : ℝ) : Prop where
  size : ∀ {y z U v C L}, Planar N S j η y z C → Vertical N S j U v L →
    OrderSum (weight N) j (P y z U v) ∧ orderNorm (weight N) j (P y z U v) ≤ extraCost D η C L N
  linear : ∀ {y z U v C L y' z' U' v' C' L'}, Planar N S j η y z C → Vertical N S j U v L →
    Planar N S j η y' z' C' → Vertical N S j U' v' L' → ∀ r : ℂ,
    P (r • y + y') (r • z + z') (r • U + U') (r • v + v') =
      r • P y z U v + P y' z' U' v'

structure Compatible (N : ℤ) (P : Law a b (Paths a b)) (M : Law a b (Data a b))
    (j : ℕ) (η D : ℝ) : Prop where
  sup : Lower N (supScale a b) P j η D
  mass : Lower N (massScale a b) M j η D
  map : ∀ {y z U v C L}, Planar N (supScale a b) j η y z C → Vertical N (supScale a b) j U v L →
    incl a b ∘ P y z U v = M y (incl a b ∘ z) U (incl a b ∘ v)

theorem Lower.near {P : Law a b E} {O : Output a b E} (n : 0 < N)
    (l : O.Linear N j) (u : Bounds T g c O j η C L Q) (s : Lower N S P j η D)
    (v : Q + extraCost D η C L N ≤ 1/2) :
    Near (weight N) j (O.applyLaw (principal T g c + P)) := by
  apply near_of_small T g c u _ _ v
  · intro f w h t r
    have m := principal_linear T g c n l u h t r
    have z := s.linear (u h).plane (u h).micro (u t).plane (u t).micro r
    obtain ⟨e₁,e₂,e₃,e₄⟩ := l h t r
    change O.applyLaw (principal T g c) _ + O.applyLaw P _ = r •
      (O.applyLaw (principal T g c) f + O.applyLaw P f) + (O.applyLaw (principal T g c) w + O.applyLaw P w)
    rw [m,smul_add,add_add_add_comm]
    simp only [Output.applyLaw,e₁,e₂,e₃,e₄,z]
  intro f h
  have e : O.applyLaw (principal T g c + P) f - O.applyLaw (principal T g c) f =
      O.applyLaw P f := add_sub_cancel_left _ _
  rw [e]
  obtain ⟨l₁,l₂⟩ := s.size (u h).plane (u h).micro
  refine ⟨l₁,l₂.trans_eq ?_⟩
  unfold extraCost
  ring

end

/-! ## A uniform right inverse against all admissible perturbations -/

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

variable {D : ℝ}

theorem Compatible.combined (n : 0 < N) (u : Joint g c F G j η C L Q J)
    (w : Compatible N P M j η D) :
    Intertwines (weight N) j (incl a b) (F.applyLaw (principal (supTimes a b) g c + P))
      (G.applyLaw (principal (massTimes a b) g c + M)) := by
  intro f t
  obtain ⟨h,l,v,z⟩ := u.common t
  have m : incl a b ∘ F.applyLaw P f = G.applyLaw M (incl a b ∘ f) := by
    unfold Output.applyLaw
    rw [← h,← l,← v,← z]
    exact w.map (u.sup t).plane (u.sup t).micro
  have e := principal_common g c n u t
  change incl a b ∘ (F.applyLaw (principal (supTimes a b) g c) f + F.applyLaw P f) =
    G.applyLaw (principal (massTimes a b) g c) _ + G.applyLaw M _
  rw [← e,← m]
  funext i
  simp only [Function.comp_apply,Pi.add_apply,map_add]

theorem uniform_inverse (p : A < B) (j : ℕ) (D : ℝ) :
    ∃ η C L J : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b} (g : Dilation A B a b (TwoModes.rate N)),
      ∀ {P : Law a b (Paths a b)} {M : Law a b (Data a b)}, Compatible N P M j η D →
      ∃ F G, Inverse N (principal (supTimes a b) g c + P)
        (principal (massTimes a b) g c + M) F G j η C L J := by
  obtain ⟨η,C,L,J,v,l,h₁,h₂,h₃,t⟩ := prepared c p j D
  refine ⟨η,2*C,2*L,2*J,v,l,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [t] with N s
  refine ⟨s.1,?_⟩
  intro a b g P M r
  obtain ⟨F,G,Q,u,w⟩ := s.2 g
  exact Joint.repair g c u v.le h₁ h₂ h₃
    (Lower.near _ g c s.1 u.linear₁ u.sup r.sup w)
    (Lower.near _ g c s.1 u.linear₂ u.mass r.mass w) (r.combined g c s.1 u)

end

end Assembly

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Assembly.vertical_linear
#print axioms MigrationGeometry.Carrier.Assembly.vertical_map
#print axioms MigrationGeometry.Carrier.Assembly.principal_linear
#print axioms MigrationGeometry.Carrier.Assembly.principal_common
#print axioms MigrationGeometry.Carrier.Assembly.Lower.near
#print axioms MigrationGeometry.Carrier.Assembly.Compatible.combined
#print axioms MigrationGeometry.Carrier.Assembly.uniform_inverse
