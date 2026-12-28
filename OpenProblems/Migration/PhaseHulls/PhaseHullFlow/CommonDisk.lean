import PhaseHullFlow.ActualModulus

/-! # A disk of the stated explicit radius in every physical hull -/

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

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

open Angular Angular.Relative
variable {R₀ : ℝ}
theorem sharp.medium (w : sharp z d M) (p : 0<d) :
    Medium P (diffusion d) (diffusion M) (Relative.coeff mean z) := by
  have m := cycle.mean_pos
  refine ⟨z.period,diffusion_pos p,?_,?_⟩
  · rw [←uIcc_of_le z.period.le]
    exact continuousOn_const.mul (z.au.cont.pow 8)
  intro x i
  unfold Relative.coeff diffusion
  rw [show 8=4*2 by decide,pow_mul]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le (w x i).1 2) (by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (w x i).2 2) (by positivity)⟩

theorem track_choice (p : 0<d) (j : d≤M) (L : ℝ) :
    ∃ R₀≥L,∀ z : Slice P,sharp z d M → Band z mean (diffusion d) (diffusion M) R₀ := by
  let C := diffusion M
  have m := p.trans_le j
  have v : 0<C := diffusion_pos m
  let R₀ := max (max L 1) (max (max C (√M)) (max (C*(1/√d)) (1/√d)))
  have c : L≤R₀ ∧ 1≤R₀ ∧ C≤R₀ ∧ √M≤R₀ ∧ C*(1/√d)≤R₀ ∧ 1/√d≤R₀ := by
    unfold R₀;simp
  obtain ⟨r,a,b,k,e,l⟩ := c
  refine ⟨R₀,r,fun z w => ⟨w.medium p,a,b,?_,?_,?_⟩⟩
  · intro x i
    rw [Relative.speed,←mul_div_assoc,mul_one]
    exact (one_le_div (sq_pos_of_pos (z.positive x))).mpr ((w.speed i).2.trans k)
  · intro x i
    exact (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr p) (w.speed i).1) v.le).trans e
  intro x i
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr p) (w.speed i).1).trans l
end Radius

end

/-! ## The explicit modulus at an earlier regular time -/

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

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

open Angular Angular.Relative
variable {R₀ : ℝ}
variable (motion : Motion a b mean G D N Z X Y) (reg : Regular a b G D Z X Y)
    (band₀ : ∀ v∈G,sharp (Z v) d M)
include motion reg band₀

theorem earlier (p : 0<d) (j : d≤M) (v : 0<T) (k : periodAt d≤P)
    (i : s∈G) (l : t∈G) (a₀ : 0≤s) (c₀ : s≤t) (b₀ : t≤T)
    (m : turn (Z t)≤allowanceTurn d M T)
    (u : x∈Icc 0 P) (w : y∈Icc 0 P) (o : x<y) (d₀ : y-x≤2*radiusScale d M T) :
    dist (actual (Z s) x) (actual (Z s) y)≤1 := by
  obtain ⟨f,z,h₁,h₂⟩ := begin_angle p j v k b₀ m
  have m₁ := rates p j
  have e₁ := (Z t).period
  have n : 0< initialBound d M T := mul_pos
    (gaussNorm_pos (period_pos p) m₁.pos (by positivity) _) (budget_bounds p j v).1
  obtain ⟨h,q,_,q₀⟩ := small_scale e₁ m₁.pos m₁.power n v
  obtain ⟨L,r⟩ := charts e₁ q (Angular.variation P f) (diffusion M)
  obtain ⟨R₀,y₀,y₁⟩ := track_choice (P:=P) p j L
  have run : Track a b mean (diffusion d) (diffusion M) R₀ G D N Z X Y :=
    ⟨motion,reg,fun t e => y₁ _ (band₀ _ e)⟩
  have h₀ := (scale_bounds p j v).1
  let δ := min (h^2) (radiusScale d M T^2)
  have r₀ : 0<δ := by unfold δ;positivity
  apply closed_at_zero (k:=extra d M T)
  intro ε e
  have e₂ := lt_min e zero_lt_one
  let plan := anglePlan m₁ (Charts_larger r y₀) e₁ v r₀ (variation_nonneg e₁ f) e₂
    (initialBound d M T) t (fun a h => q₀ h (min_le_left _ _) b₀ a e₂ (min_le_right _ _))
  have base : plan.state t f := ⟨a₀.trans c₀,b₀,h₁,h₂ _ r₀ _⟩
  have e₃ : 0<extra d M T := by unfold extra;positivity
  refine (run.modulus plan i l a₀ c₀ base z (L:=1+min ε 1*extra d M T)
    ?_ u w o d₀).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_left _ _) e₃.le))
  intro g r
  exact final_scale p j v e₁ b₀ a₀ e₂ (min_le_right _ _) r.2.2.2
end Radius

end

/-! ## A short-turn interval on every regular slice near the start -/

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

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

open Angular Angular.Relative
variable {R₀ : ℝ}
theorem short_earlier (motion : Motion a b mean G D N Z X Y) (reg : Regular a b G D Z X Y)
    (band₀ : ∀ v∈G,sharp (Z v) d M)
    (p : 0<d) (j : d≤M) (v : 0<T) (k : periodAt d≤P)
    (i : s∈G) (l : t∈G) (a₀ : 0≤s) (c₀ : s≤t) (b₀ : t≤T)
    (m : turn (Z t)≤allowanceTurn d M T) :
    short_turn (Z s) (radiusScale d M T) := by
  have h (x) (u : x∈Icc 0 P) (y) (w : y∈Icc 0 P) (o : x≤y) (z : y-x≤2*radiusScale d M T) :
      dist (actual (Z s) x) (actual (Z s) y)≤1 := by
    rcases o.eq_or_lt with r|r
    · simp [r]
    exact earlier motion reg band₀ p j v k i l a₀ c₀ b₀ m u w r z
  intro x u y w r
  have k : dist (actual (Z s) x) (actual (Z s) y)≤1 := by
    rw [abs_le] at r
    rcases le_total x y with o|o
    · exact h x u y w o (by linarith only [r.1])
    rw [dist_comm];exact h y w x u o r.2
  have e := pow_le_pow_left₀ dist_nonneg k 2
  rw [chord_sq,one_pow] at e
  exact e

theorem near_zero (run : PhysicalPhase ps P K H τ m₁ ρ X Y W₁ W₂ Z)
    (f₀ : ∀ᵐ t,t∈Ioo 0 T → band Z d M t)
    (p : 0<d) (u : P∈Icc (periodAt d) (periodAt M)) :
    near_start Z (days 0 T K H τ m₁ ρ X Y Z) (radiusScale d M T) (1/√M) := by
  have v := run.select.scale.span
  obtain ⟨t,i,_,m⟩ := choose_day run f₀ p u.2
  have j := at_day run f₀ i 0 (left_mem_Icc.mpr (Z t).period.le)
  refine ⟨t,i.1.1,?_⟩
  intro s w l
  refine ⟨?_,fun _ r => (at_day run f₀ w).lower r⟩
  obtain ⟨a,h,g⟩ := exists_between w.1.1
  obtain ⟨b,y,z⟩ := exists_between i.1.2
  have r := run.on_interval ⟨h,g.trans w.1.2⟩ ⟨i.1.1.trans y,z⟩ (g.trans (l.trans y))
  have q : days a b K H τ m₁ ρ X Y Z ⊆ days 0 T K H τ m₁ ρ X Y Z :=
    fun _ r => ⟨Ioo_subset_Ioo h.le z.le r.1,r.2⟩
  exact short_earlier r.motion r.tests (fun _ i => at_day run f₀ (q i)) p
    (j.1.trans j.2) v u.1 ⟨⟨g,l.trans y⟩,w.2⟩ ⟨⟨g.trans l,y⟩,i.2⟩
    w.1.1.le l.le i.1.2.le m
end Radius

end

/-! ## The common disk on a material subsequence -/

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

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

theorem subsequence_disk (prof : Profile u₁ P τ m₁ X Y) (bounds : ∀ n,Slab (ps n) d)
    (law : Distribution u₁ τ m₁ ν)
    (run : PhysicalPhase ps P K H τ m₁ ρ (inPhase m₁ τ ν X Y X)
      (inPhase m₁ τ ν X Y Y) W₁ W₂ Z) :
    ∀ᶠ n in atTop,common (ps n) (commonRadius d M T) := by
  have l := period_bounds prof bounds
  have e := physical_band prof bounds law run
  have p := (bounds 0).pos
  have m := (ps 0).duration
  have b := (ps 0).bd
  have a := near_zero run e p l
  obtain ⟨t,i,_,_⟩ := choose_day run e p l.2
  have r := at_day run e i 0 (left_mem_Icc.mpr (Z t).period.le)
  obtain ⟨w,_,k,_⟩ := scale_bounds p (r.1.trans r.2) m
  have z := phase_disk prof law run w (by linarith only [k,l.1,w])
    (show 0<1/√M by positivity) a
  rwa [show radiusScale d M T*(1/√M)/12=commonRadius d M T by unfold commonRadius;ring] at z

theorem finite_disk (g : ∀ n,Slab (ps n) c) (x : Tendsto k₁ atTop atTop) :
    ∃ n,common (ps n) (commonRadius c M T) := by
  obtain ⟨j,_,C,u,P,τ,m₁,X,Y,v⟩ :=
    Geometry.select (fun n => (g n).smooth) (fun n => (g n).trim) x
  obtain ⟨k,y,ν,d⟩ := distribution v
  have f := v.subsequence y.tendsto_atTop
  obtain ⟨ρ,Z,a⟩ := get_physical f d
  obtain ⟨n,h⟩ := (subsequence_disk f (fun n => g (j (k n))) d a).exists
  exact ⟨j (k n),h⟩

theorem common_disk (p : 0<c) (i : c<M) (v : 0<T) :
    0<commonRadius c M T ∧
      ∃ K₀>0,∀ K≥K₀,∀ q : Flow T K M,Slab q c → common q (commonRadius c M T) := by
  refine ⟨commonRadius_pos p i.le v,?_⟩
  by_contra! bad
  have z (n : ℕ) := bad (n+1) (by positivity)
  choose k₁ b ps g h using z
  have a : Tendsto k₁ atTop atTop := tendsto_atTop_mono
    (fun n => (show (n:ℝ)≤n+1 by linarith).trans (b n)) tendsto_natCast_atTop_atTop
  obtain ⟨n,o⟩ := finite_disk g a
  exact h n o
end Radius

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Radius.sharp.medium
#print axioms MigrationGeometry.PhaseHulls.Radius.track_choice
#print axioms MigrationGeometry.PhaseHulls.Radius.earlier
#print axioms MigrationGeometry.PhaseHulls.Radius.short_earlier
#print axioms MigrationGeometry.PhaseHulls.Radius.near_zero
#print axioms MigrationGeometry.PhaseHulls.Radius.subsequence_disk
#print axioms MigrationGeometry.PhaseHulls.Radius.common_disk
