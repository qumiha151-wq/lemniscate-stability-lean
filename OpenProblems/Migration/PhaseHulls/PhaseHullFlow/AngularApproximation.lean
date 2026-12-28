import PhaseHullFlow.DiffusionBudget

/-! # Approximation by implicit angular comparisons over regular times -/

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

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

structure Plan (P α Λ R : ℝ) where
  state : ℝ → (ℝ → ℝ) → Prop
  ref : (ℝ → ℝ) → ℝ → ℝ
  limit : ℝ
  pos : 0<limit
  lens : ∀ {t f},state t f → Lens P R f (ref f)
  advance : ∀ {s t A f},0≤s → s<t → t-s≤limit → Medium P α Λ A → state t f →
    ∃ g q,Step P (t-s) A f g q ∧ state s g ∧
      ∀ x∈Icc (0:ℝ) P,|ref g x-ref f x|≤(t-s)*R

theorem Charts_larger (p : Charts P h K Λ L) (k : L≤R) : Charts P h K Λ R := by
  refine ⟨p.pos.trans_le k,p.scale,?_,?_⟩
  · intro f u v w
    have a := p.good u v w
    exact ⟨a.reg,a.close,a.same,a.slope.mono fun _ i j => (i j).trans k⟩
  intro α A δ f g q a b c x i
  exact (p.time a b c x i).trans (mul_le_mul_of_nonneg_left k b.time.le)

def anglePlan (r : Rates α Λ γ ν) (m : Charts P h K Λ R) (p : 0<P)
    (z : 0<T) (d : 0<ρ) (k : 0≤K) (e : 0<ε) (C s : ℝ)
    (a : ∀ {t f},0≤t → Envelope P γ ν ρ s C K ε t f → Osc P h (1/300) f) :
    Plan P α Λ R where
  state t f := 0≤t ∧ t≤T ∧ circ P f ∧ Envelope P γ ν ρ s C K ε t f
  ref := smooth P h
  limit := stepMax P γ ν ρ T K ε
  pos := stepMax_pos p r.pos d z k e ν
  lens := fun ⟨i,_,u,v⟩ => ⟨v.data,u,m.good v.data v.total (a i v)⟩
  advance := by
    intro u t A f i j y med l
    obtain ⟨_,b,c,w⟩ := l
    obtain ⟨g,q,v⟩ := med.solve (sub_pos.mpr j) w.data
    have h := w.next r med v d z b y
    exact ⟨g,q,v,⟨i,j.le.trans b,circ_change c v.seam,h⟩,m.time med v h.total⟩
end Relative
end Angular

end

/-! ## A common refinement size for one block -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem fine_mesh (w : Clock a b G D N) (p : 0<P) (u : 0<R) (v : 0<α)
    (e : 0<ε) (k : 0<η) (plan : Plan P α Λ R) :
    ∃ h>0,∀ s∈G,∀ t∈G,s<t → t-s≤h →
      t-s≤plan.limit ∧ smallTime P R α ε*(N t-N s)≤η ∧ fine P R α*(t-s)≤ε ∧ N t-N s≤1 := by
  have j := smallTime_pos p u v e
  have l := fine_pos p u v
  obtain ⟨δ,d,m⟩ := short_clock w (show 0<min 1 (η/smallTime P R α ε) by positivity)
  let h := min (min plan.limit δ) (ε/fine P R α)
  have a := plan.pos
  refine ⟨h,by unfold h;positivity,?_⟩
  intro s i t y o r
  obtain ⟨c,q⟩ := le_min_iff.mp r
  obtain ⟨c₁,c₂⟩ := le_min_iff.mp c
  have g := m t y s i (by rwa [abs_of_pos (sub_pos.mpr o)])
  obtain ⟨n,b⟩ := le_min_iff.mp ((le_abs_self _).trans g)
  exact ⟨c₁,by rw [mul_comm];exact (le_div_iff₀ j).mp b,
    by rw [mul_comm];exact (le_div_iff₀ l).mp q,n⟩

def ledger (P a b R α η : ℝ) (N J : ℝ → ℝ) (t x : ℝ) :=
  mark a b (interest P R α) η N J t x

def residualAt (z : Slice P) (plan : Plan P α Λ R) (g : ℝ → ℝ) :=
  energy z g (plan.ref g)

theorem strict_penalty (r : ledger P a b R α η N J t x<L) (y : ℝ) :
    ∃ ε>0,ledger P a b R α η N J t (x+ε*y)<L := by
  have u : Tendsto (fun ε => ledger P a b R α η N J t (x+ε*y)) (𝓝[>] 0)
      (𝓝 (ledger P a b R α η N J t x)) := by
    have c : Continuous (fun ε => ledger P a b R α η N J t (x+ε*y)) := by
      unfold ledger mark;fun_prop
    simpa only [zero_mul,add_zero] using (c.continuousAt (x:=0)).continuousWithinAt
      (s:=Ioi 0) |>.tendsto
  exact (eventually_mem_nhdsWithin.and (u.eventually (gt_mem_nhds r))).exists
end Relative
end Angular

end

/-! ## A strict error bound propagates across a frozen block -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem drop_cost (r : ledger P a b R α η N J t (x+ε*y)<L)
    (e : 0<ε) (k : 0≤y) : ledger P a b R α η N J t x<L := by
  unfold ledger mark at *
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg e.le k)) (exp_pos _).le)
    le_rfl) r

theorem Track.block (run : Track a b β α Λ R G D N S X Y) (plan : Plan P α Λ R)
    (k : 0<η) (c : Allowance a b J) (i : s∈G) (j : t∈G) (z : 0≤s) (o : s≤t)
    (w : Frozen P β α Λ R G D J S s t A) (u : plan.state t f)
    (h : ledger P a b R α η N J t (residualAt (S t) plan f)<L) :
    ∃ g,plan.state s g ∧ ledger P a b R α η N J s (residualAt (S s) plan g)<L := by
  obtain ⟨med,y⟩ := w
  obtain ⟨ε,e,d⟩ := strict_penalty h (dirichlet P A f)
  have p := (run.band _ i).pos
  have cw := run.motion.clock
  obtain ⟨δ,g,m⟩ := fine_mesh cw med.per p med.pos e k plan
  let test := fun v => ∃ l,plan.state v l ∧
    ledger P a b R α η N J v (residualAt (S v) plan l+ε*dirichlet P A l)<L
  suffices test s by
    obtain ⟨l,v,r⟩ := this
    exact ⟨l,v,drop_cost r e (med.nonnegative (plan.lens v).data)⟩
  apply across cw i j o test ⟨f,u,d⟩ g
  intro x a₁ r a₂ l₁ l₂ q n v
  obtain ⟨l,h₁,h₂⟩ := v
  obtain ⟨n₁,n₂,n₃,n₄⟩ := m x a₁ r a₂ q n
  obtain ⟨f₁,q₁,step,h₃,h₄⟩ := plan.advance (z.trans l₁) q n₁ med h₁
  have paid₁ := fun v (a : v∈G) (d : v∈Icc x r) => y v a (Icc_subset_Icc l₁ l₂ d)
  have b₁ := run.step_bound a₁ a₂ (plan.lens h₃) (plan.lens h₁) med step e n₂ n₃ n₄ h₄ c.int paid₁
  have b₂ := c.merge cw (interest_pos med.per p med.pos) k a₁ a₂ q.le
    (add_nonneg (energy_nn _ _ _) (mul_nonneg e.le (med.nonnegative (plan.lens h₁).data))) b₁
  exact ⟨f₁,h₃,lt_of_le_of_lt b₂ h₂⟩
end Relative
end Angular

end

/-! ## Approximation of the actual earlier tangent by angular states -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem Track.approx (run : Track a b β α Λ R G D N S X Y) (plan : Plan P α Λ R)
    (i : s∈G) (j : t∈G) (z : 0≤s) (o : s≤t) (u : plan.state t f)
    (m : Matches (S t) f) (e : 0<ε) :
    ∃ g,plan.state s g ∧ energy (S s) g (plan.ref g)<ε := by
  have w := run.band _ i
  have p := w.medium.per
  have r := w.pos
  have l := w.medium.pos
  have c := run.motion.clock
  have v := interest_pos p r l
  have d := penalty_pos r l
  have y := (w.medium.nz (left_mem_Icc.mpr p.le)).trans_le
    (w.medium.band 0 (left_mem_Icc.mpr p.le)).2
  obtain ⟨K,k,a₁⟩ := reserve_small c (2*penalty R α*Λ^2) (interest P R α) e
  let J := provision D R α Λ K
  have h : Allowance a b J := reserve_good c (by positivity) k
  have b₁ := inv_pos.mpr k
  let test := fun v => ∃ l,plan.state v l ∧
    ledger P a b R α K⁻¹ N J v (residualAt (S v) plan l)<ε
  have base : test t := by
    refine ⟨f,u,?_⟩
    rw [residualAt,energy_zero m]
    exact lt_of_le_of_lt (h.upper c j b₁ _) a₁
  obtain ⟨δ,q,n⟩ := run.freeze i k
  suffices test s by
    obtain ⟨g,g₁,g₂⟩ := this
    exact ⟨g,g₁,lt_of_le_of_lt (h.lower c i v b₁ (energy_nn _ _ _)) g₂⟩
  apply across c i j o test base q
  intro x l₁ y l₂ x₁ _ x₂ x₃ r₀
  obtain ⟨A,a₀⟩ := n x l₁ y l₂ x₃
  obtain ⟨g,u₁,u₂⟩ := r₀
  exact run.block plan b₁ h l₁ l₂ (z.trans x₁) x₂.le a₀ u₁ u₂
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.anglePlan
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Charts_larger
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.fine_mesh
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.strict_penalty
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.block
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.approx
