import PhaseHullFlow.HullPassage

/-! # Uniform strict inclusion in the original flow -/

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

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

/-- Together with the fields of Flow these are the original two-sided bounds. -/
structure Slab (p : Flow T K M) (c : ℝ) : Prop where
  smooth : SmoothStart p
  pos : 0<c
  length : ∀ t∈Icc 0 T,c≤p.size t
  floor : ∀ t∈Icc 0 T,∀ x∈Icc 0 p.shape.period,c*K^2≤‖stress (p.shape.position t) x‖

theorem Slab.trim (g : Slab p c) : Annular p (min c 1) :=
  ⟨lt_min g.pos zero_lt_one,min_le_right _ _,fun t i => (min_le_left _ _).trans (g.length t i),
    fun t i x j => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg K)).trans
      (g.floor t i x j)⟩

def initialSize (p : Flow T K M) :=
  ∫ x in 0..p.shape.period,speed (p.shape.position 0) x*|force (p.shape.position 0) x|

theorem initial_identity (p : Flow T K M) :
    scale K*spend (dataAt p 0) = initialSize p/K^4 := by
  unfold initialSize spend line
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  change 1/K^2*(speed (p.shape.position (max 0 0)) x/K*
    |force (p.shape.position (max 0 0)) x/K|)=_
  rw [max_self,abs_div,abs_of_pos p.zoom]
  ring

theorem initial_pos (p : Flow T K M) : 0 ≤ initialSize p/K^4 :=
  (mul_nonneg (dataAt p 0).high.le (spend_pos _)).trans_eq (initial_identity p)
end Disk

end

/-! ## The squared force hypothesis with its stated power of K -/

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

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

theorem force_square (S : Sample P ε) (b : 0<M) (i : S.len≤M) :
    (spend S)^2≤M*S.diss := by
  let r := spend S/M
  have a := S.df.continuous
  have l := line_le S (f:=fun x => (2*r)*|S.f x|) (g:=fun x => r^2+S.f x^2)
    (continuous_const.mul a.abs) (continuous_const.add (a.pow 2))
    (fun x => by nlinarith only [sq_nonneg (r-|S.f x|),sq_abs (S.f x)])
  rw [line_scale,line_add _ (g:=fun x => S.f x^2) (continuous_const (y:=r^2)) (a.pow 2),line_const] at l
  have q : 2*r*spend S≤r^2*M+S.diss := l.trans
    (add_le_add (mul_le_mul_of_nonneg_left i (sq_nonneg _)) (le_refl _))
  unfold r at q
  field_simp at q
  linarith only [q]

theorem squared_suffices (p : Flow T K M) (u : 0<r)
    (h : p.shape.dissipation 0≤(r^2/M)*K^7) : initialSize p≤r*K^4 := by
  have l : (dataAt p 0).len≤M := by
    rw [Geometry.len _ le_rfl,Flow.size,div_le_iff₀ p.zoom]
    exact p.length _ ⟨le_rfl,p.duration.le⟩
  have q := force_square _ p.bd l
  rw [cost _ le_rfl] at q
  have j : 0<K := p.zoom
  have z : 0<M := p.bd
  have a : spend (dataAt p 0)≤r*K^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine q.trans ?_
    change M*(p.shape.dissipation 0/K^3) ≤ _
    field_simp at h ⊢
    nlinarith only [h]
  rw [←div_le_iff₀ (pow_pos j 4),←initial_identity]
  change 1/K^2 * spend (dataAt p 0) ≤ r
  field_simp
  exact a.trans_eq (mul_comm _ _)
end Disk

end

/-! ## Closing the initial force condition under subsequences -/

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

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

variable {aa bb ss tt rr : ℕ → ℝ} {m : ℕ → ℕ}

theorem early (i : ∀ n,initialSize (ps n)≤rr n*(k₁ n)^4) (h : Tendsto rr atTop (𝓝 0)) :
    calm ps 0 := by
  refine ⟨id,tendsto_id,?_⟩
  have v (n : ℕ) : Detector.paid ps 0 (id n)=initialSize (ps n)/(k₁ n)^4 := by
    simp only [Detector.paid,id,Flow.initial,initial_identity]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact (initial_pos _).trans_eq (v n).symm
  intro n
  exact (v n).trans_le ((div_le_iff₀ (pow_pos (ps n).zoom _)).mpr (i n))

theorem finite_gap (q : 0<δ) (g : ∀ n,Slab (ps n) c) (x : Tendsto k₁ atTop atTop)
    (i : ∀ n,ss n∈Icc 0 T) (l : ∀ n,tt n∈Icc 0 T)
    (w : ∀ n,ss n+δ≤tt n)
    (h : (∀ n,δ≤ss n) ∨ (∀ n,initialSize (ps n)≤rr n*(k₁ n)^4)) (r : Tendsto rr atTop (𝓝 0)) :
    ∃ n,margin (ps n) (ss n) (tt n) (rr n) := by
  obtain ⟨j,z,C,u,P,τ,m₁,X,Y,v⟩ :=
    Geometry.select (fun n => (g n).smooth) (fun n => (g n).trim) x
  obtain ⟨k,y,ν,d⟩ := distribution v
  have f := v.subsequence y.tendsto_atTop
  obtain ⟨ρ,Z,a⟩ := get_physical f d
  have b := (z.comp y).tendsto_atTop
  let m := j ∘ k
  obtain ⟨n,p⟩ := transfer_gap f d a (ss:=ss ∘ m) (tt:=tt ∘ m) (rr:=rr ∘ m) q
    (fun n => i (m n)) (fun n => l (m n)) (fun n => w (m n))
    (h.imp (fun t n => t (m n)) (fun t => early (fun n => t (m n)) (r.comp b))) (r.comp b)
  exact ⟨m n,p⟩
end Disk

end

/-! ## Uniform finite-frequency theorems including the initial slice -/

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

namespace Disk
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

theorem either_subsequence {P Q : ℕ → Prop} (h : ∀ n,P n ∨ Q n) :
    ∃ m : ℕ → ℕ,Tendsto m atTop atTop ∧ ((∀ n,P (m n)) ∨ ∀ n,Q (m n)) := by
  rcases (frequently_or_distrib (f:=(atTop : Filter ℕ))).mp (Eventually.of_forall h).frequently with f|f
  · choose m b d using fun n => ((eventually_ge_atTop n).and_frequently f).exists
    exact ⟨m,tendsto_atTop_mono b tendsto_id,Or.inl d⟩
  choose m b d using fun n => ((eventually_ge_atTop n).and_frequently f).exists
  exact ⟨m,tendsto_atTop_mono b tendsto_id,Or.inr d⟩

theorem strict_hulls (c M T : ℝ) (q : 0<δ) :
    ∃ K₀>0,∃ r>0,∃ η>0,∀ K≥K₀,∀ p : Flow T K M,Slab p c →
      ∀ s∈Icc 0 T,∀ t∈Icc 0 T,s+δ≤t →
      (δ≤s ∨ initialSize p≤η*K^4 ∨ p.shape.dissipation 0≤(η^2/M)*K^7) → margin p s t r := by
  by_contra! bad
  let R (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pos (n) : 0<R n := by unfold R;positivity
  have z (n : ℕ) := bad (n+1) (by positivity) (R n) (pos n) (R n) (pos n)
  choose k₁ b ps g ss i tt l v y w using z
  have h (n) : δ≤ss n ∨ initialSize (ps n)≤R n*(k₁ n)^4 :=
    (y n).imp_right fun u => u.elim id (squared_suffices (ps n) (pos n))
  obtain ⟨m,u,p⟩ := either_subsequence h
  have a : Tendsto k₁ atTop atTop := tendsto_atTop_mono
    (fun n => (show (n:ℝ)≤n+1 by linarith).trans (b n)) tendsto_natCast_atTop_atTop
  have e : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,o⟩ := finite_gap (k₁:=k₁ ∘ m) (ps:=fun n => ps (m n)) (ss:=ss ∘ m) (tt:=tt ∘ m)
    q (fun n => g (m n)) (a.comp u) (fun n => i (m n)) (fun n => l (m n))
    (fun n => v (m n)) p (e.comp u)
  exact w (m n) o
end Disk

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Disk.Slab.trim
#print axioms MigrationGeometry.PhaseHulls.Disk.initial_identity
#print axioms MigrationGeometry.PhaseHulls.Disk.initial_pos
#print axioms MigrationGeometry.PhaseHulls.Disk.force_square
#print axioms MigrationGeometry.PhaseHulls.Disk.squared_suffices
#print axioms MigrationGeometry.PhaseHulls.Disk.early
#print axioms MigrationGeometry.PhaseHulls.Disk.finite_gap
#print axioms MigrationGeometry.PhaseHulls.Disk.strict_hulls
