import PhaseHullFlow.BranchVariation

/-! # Two material tests over short physical intervals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

theorem rise_cost (p : Flow T K M) {U : ℝ → ℝ} (y : Continuous U)
    (w : ∀ x∈Ioo 0 T,∃ u,HasDerivAt U u x ∧ u≤a+b*p.loss x)
    (k : 0≤b) (i : s∈Icc 0 T) (j : t∈Icc 0 T) (e : s≤t) :
    U t-U s≤a*(t-s)+b*M^2 := by
  let f := fun x => U x-(a*x-b*p.energy x)
  have z : ContinuousOn f (Icc 0 T) :=
    y.continuousOn.sub ((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.mul (p.ce.mono Icc_subset_Ici_self)))
  let d := fun x => deriv U x-(a*1-b*(-p.loss x))
  have m (x) (r : x∈interior (Icc 0 T)) : HasDerivAt f (d x) x ∧ d x≤0 := by
    rw [interior_Icc] at r
    obtain ⟨u,h,l⟩ := w x r
    have t' : HasDerivAt p.energy (-p.loss x) x := Material.dE p.flow r.1 _
    unfold d
    rw [h.deriv]
    exact ⟨h.fun_sub (((hasDerivAt_id' x).const_mul a).fun_sub (t'.const_mul b)),by linarith only [l]⟩
  have v := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) z
    (fun x r => (m x r).1.hasDerivWithinAt) (fun x r => (m x r).2) i j e
  unfold f at v
  linarith only [v,mul_le_mul_of_nonneg_left (p.bounded i) k,mul_nonneg k (p.positive t)]

def delay (K M L ε r u : ℝ) := L*(r*K*u+(r⁻¹+ε)*M^2)

theorem loss_step {K₀ : ℝ} (p : Flow T K M) (j : t∈Icc 0 T)
    (h : (dataAt p t).Bounds c K₀) (a : 0<r) :
    spend (dataAt p t)+scale K*(dataAt p t).diss ≤ r*K₀+(r⁻¹+scale K)*p.loss t := by
  have z := forced_cost (dataAt p t) a
  rw [cost p j.1] at z ⊢
  linarith only [z,mul_le_mul_of_nonneg_left h.len a.le]
end Detector

end

/-! ## The two tests on a finite annular slab -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def baseK (c M : ℝ) := Sample.budget c (allowance M)
structure Inputs (p : Flow T K M) (c d L : ℝ) (J : Projection) (F : ℝ → ℝ) : Prop where
  initial : SmoothStart p
  slab : Annular p c
  small : Ready K c M
  depth : ∀ t∈Icc 0 T,∀ x,|Geometry.point p J t x|≤d
  smooth : ContDiff ℝ ∞ F
  pos : ∀ x,0≤F x
  localCap : Cap (baseK c M) d c L F


namespace Inputs
variable (run : Inputs p c d L J F)
include run


theorem rates_at (i : t∈Ioo 0 T) (h : 0<r) :
    ∃ y z,HasDerivAt (valueJ c p J F) y t ∧ HasDerivAt (valueE p J F) z t ∧
      |y| ≤ L*(r*baseK c M)+L*(r⁻¹+scale K)*p.loss t ∧
      z ≤ L*(r*baseK c M)+L*(r⁻¹+scale K)*p.loss t := by
  have k := Ioo_subset_Icc_self i
  have l := run.slab.bounds run.small k
  refine ⟨_,_,rateJ run.smooth i.1 l J,rateE run.smooth i.1 J,?_⟩
  have u := zero_le_one.trans run.localCap.pos
  have v := mul_le_mul_of_nonneg_left (loss_step p k l h) u
  have y := run.localCap.branch run.smooth l (lane p J t) (run.depth t k)
  have z := run.localCap.bending run.smooth run.pos l (lane p J t) (run.depth t k)
  have q : 0≤(dataAt p t).diss := by rw [cost _ k.1];exact p.pos_loss _
  have g := mul_nonneg u (mul_nonneg (dataAt p t).high.le q)
  unfold baseK at *
  constructor <;> linarith only [v,y,z,g]
end Inputs
end Detector

end

/-! ## Uniform control at two physical times -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

namespace Inputs
variable (run : Inputs p c d L J F)
include run

theorem compare_tests (i : s∈Icc 0 T) (j : t∈Icc 0 T) (e : s≤t) (h : 0<r) :
    |valueJ c p J F t-valueJ c p J F s| ≤ delay (baseK c M) M L (scale K) r (t-s) ∧
    valueE p J F t-valueE p J F s ≤ delay (baseK c M) M L (scale K) r (t-s) := by
  have k := zero_le_one.trans run.localCap.pos
  have u := (dataAt p t).high
  have v : 0≤L*(r⁻¹+scale K) := by positivity
  have y := continuous_tests run.initial J run.smooth.continuous c
  have H := fun {U : ℝ → ℝ} (z : Continuous U)
    (a : ∀ x∈Ioo 0 T,∃ w,HasDerivAt U w x ∧
      w≤L*(r*baseK c M)+L*(r⁻¹+scale K)*p.loss x) => rise_cost p z a v i j e
  have b := H y.1 (by
    intro x j
    obtain ⟨_,_,a,_,q,_⟩ := run.rates_at j h
    exact ⟨_,a,(abs_le.mp q).2⟩)
  have a := H y.1.fun_neg (by
    intro x j
    obtain ⟨_,_,a,_,q,_⟩ := run.rates_at j h
    exact ⟨_,a.fun_neg,neg_le.mp (abs_le.mp q).1⟩)
  have z := H y.2 (by
    intro x j
    obtain ⟨_,_,_,f,_,q⟩ := run.rates_at j h
    exact ⟨_,f,q⟩)
  unfold delay
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [a,b,z]

theorem from_early (i : s∈Icc 0 T) :
    threshold c *valueE p J F s ≤ (1+baseK c M)*
      ((1+baseK c M)*valueJ c p J F s +
        L*(scale K*baseK c M+scale K*spend (dataAt p s))) := by
  have k := run.slab.bounds run.small i
  have b := run.localCap.spatial run.smooth k (lane p J s) (run.depth s i)
  have m : 0≤1+baseK c M := add_nonneg zero_le_one (zero_le_one.trans k.large)
  have z := mul_le_mul_of_nonneg_left b (dataAt p s).high.le
  exact (area_charge k _ run.smooth run.pos).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (by unfold baseK at *;linarith only [z])) m)
end Inputs
end Detector

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Detector.rise_cost
#print axioms MigrationGeometry.PhaseHulls.Detector.loss_step
#print axioms MigrationGeometry.PhaseHulls.Detector.Inputs.rates_at
#print axioms MigrationGeometry.PhaseHulls.Detector.Inputs.compare_tests
#print axioms MigrationGeometry.PhaseHulls.Detector.Inputs.from_early
