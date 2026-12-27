import SolitonClassification.PitchSet.RootLifting

/-! # Lift a common analytic arc through the sections and intervening strips -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation.PitchSet

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {o : E} {f : ℝ → E} {r s : E → ℝ}
    {P : E → Polynomial ℝ} {m n : ℕ} {a b : ℝ}

def Reaches (o : E) (A : Set E) :=
  ∃ f : ℝ → E,AnalyticAt ℝ f 0 ∧ f 0=o ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),f t∈A

def Along (A : Set E) (r : E → ℝ) (a : ℝ) :=
  ∀ f : ℝ → E,AnalyticAt ℝ f 0 → f 0=0 →
    (∀ᶠ t in 𝓝[>] (0:ℝ),f t∈A) → Lifted (r ∘ f) a

theorem fixed_edge (a : ℝ) : Along A (fun _ => a) a :=
  fun _ _ _ _ => ⟨1,zero_lt_one,fun _ => a,analyticAt_const,rfl,Eventually.of_forall fun _ => rfl⟩

theorem along_root [CompleteSpace E] (p : Family 0 P) (q : P 0≠0) (l : LocalMap r A)
    (j : ∀ x∈A,r x∈Ioo a b ∧ (P x).eval (r x)=0)
    (z : ∀ v∈Icc a b,(P 0).eval v=0 → v=0) : Along A r 0 := by
  intro f h k e
  have w : Family 0 (P ∘ f) :=
    ⟨fun i => (p.analytic i).comp_of_eq h k,by
      obtain ⟨n,d⟩ := p.bounded;exact ⟨n,fun x => d (f x)⟩⟩
  have v : (P ∘ f) 0≠0 := by rwa [Function.comp_apply,k]
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ),ContinuousAt (r ∘ f) t := by
    have g : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠ u in 𝓝 t,f u∈A := by
      obtain ⟨δ,d,o⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
      filter_upwards [Ioo_mem_nhdsGT d] with x i
      exact mem_of_superset (isOpen_Ioo.mem_nhds i) o
    filter_upwards [g,e,h.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t d y a
    exact (l.cont _ y).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨a.continuousAt,d⟩)
  have J : ∀ᶠ t in 𝓝[>] (0:ℝ),((P ∘ f) t).eval ((r ∘ f) t)=0 :=
    e.mono fun _ d => (j _ d).2
  have K : ∀ᶠ t in 𝓝[>] (0:ℝ),(r ∘ f) t∈Icc a b :=
    e.mono fun _ d => Ioo_subset_Icc_self (j _ d).1
  obtain ⟨u,w'⟩ := root_limit c w v J isCompact_Icc K
  have B : (P 0).eval u=0 := by
    have d : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      simpa only [k] using (h.continuousAt.continuousWithinAt (s:=Ioi 0)).tendsto
    exact tendsto_nhds_unique ((p.joint.self_of_nhds u).continuousAt.tendsto.comp
      (d.prodMk_nhds w')) (tendsto_const_nhds.congr' (EventuallyEq.symm J))
  have := z _ (isClosed_Icc.mem_of_tendsto w' K) B
  subst u
  exact root_lift w v c w' J

end

/-! ## A single analytic section in a shrinking strip -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {o : E} {f : ℝ → E} {r s : E → ℝ}
    {P : E → Polynomial ℝ} {m n : ℕ} {a b : ℝ}

theorem interpolate {f g : ℝ → ℝ} (u : AnalyticAt ℝ f 0) (v : AnalyticAt ℝ g 0)
    (a : f 0≤0) (b : 0≤g 0) (e : ∀ᶠ t in 𝓝[>] (0:ℝ),f t<g t) :
    ∃ h : ℝ → ℝ,AnalyticAt ℝ h 0 ∧ h 0=0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),h t∈Ioo (f t) (g t) := by
  rcases a.eq_or_lt with y|y
  · refine ⟨fun t => f t+t*(g t-f t),u.add (analyticAt_id.mul (v.sub u)),by simp [y],?_⟩
    filter_upwards [e,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t k p
    have z := sub_pos.mpr k
    exact ⟨lt_add_of_pos_right _ (mul_pos p.1 z),by nlinarith only [mul_pos (sub_pos.mpr p.2) z]⟩
  rcases b.eq_or_lt with w|w
  · refine ⟨fun t => g t-t*(g t-f t),v.sub (analyticAt_id.mul (v.sub u)),by simp [←w],?_⟩
    filter_upwards [e,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t k p
    have z := sub_pos.mpr k
    exact ⟨by nlinarith only [mul_pos (sub_pos.mpr p.2) z],sub_lt_self _ (mul_pos p.1 z)⟩
  exact ⟨fun _ => 0,analyticAt_const,rfl,((u.continuousAt.eventually (gt_mem_nhds y)).and
    (v.continuousAt.eventually (lt_mem_nhds w))).filter_mono nhdsWithin_le_nhds⟩

theorem common_lift {f g : ℝ → ℝ} (u : Lifted f a) (v : Lifted g b)
    (z : a≤0) (y : 0≤b) (e : ∀ᶠ t in 𝓝[>] (0:ℝ),f t<g t) :
    ∃ d : ℕ,0<d ∧ ∃ h : ℝ → ℝ,AnalyticAt ℝ h 0 ∧ h 0=0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),h t∈Ioo (f (t^d)) (g (t^d)) := by
  obtain ⟨i,ci,p,k,rfl,m⟩ := u
  obtain ⟨j,cj,q,l,rfl,n⟩ := v
  have w : 0 < i*j := Nat.mul_pos ci cj
  have d : (fun x => p (x^j)) =ᶠ[𝓝[>] (0:ℝ)] fun x => f (x^(i*j)) := by
    filter_upwards [(positive_power cj).eventually m] with t h
    rwa [Nat.mul_comm i,pow_mul]
  have s : (fun x => q (x^i)) =ᶠ[𝓝[>] (0:ℝ)] fun x => g (x^(i*j)) := by
    filter_upwards [(positive_power ci).eventually n] with t h
    rwa [pow_mul]
  have h : AnalyticAt ℝ (fun t : ℝ => p (t^j)) 0 :=
    k.comp_of_eq (f:=fun t : ℝ => t^j) (analyticAt_id.pow _) (zero_pow cj.ne')
  have t : AnalyticAt ℝ (fun t : ℝ => q (t^i)) 0 :=
    l.comp_of_eq (f:=fun t : ℝ => t^i) (analyticAt_id.pow _) (zero_pow ci.ne')
  have E : ∀ᶠ x in 𝓝[>] (0:ℝ),p (x^j)<q (x^i) := by
    filter_upwards [(positive_power w).eventually e,d,s] with x a b c
    exact lt_of_eq_of_lt b (lt_of_lt_of_eq a c.symm)
  obtain ⟨h,A,H,M⟩ := interpolate h t (by simpa [zero_pow cj.ne'] using z)
    (by simpa [zero_pow ci.ne'] using y) E
  refine ⟨_,w,h,A,H,?_⟩
  filter_upwards [M,d,s] with x a b c
  rwa [←b,←c]

end

/-! ## Every cell in a sufficiently narrow cylinder has an incident arc -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {o : E} {f : ℝ → E} {r s : E → ℝ}
    {P : E → Polynomial ℝ} {m n : ℕ} {a b : ℝ}

theorem reached_pair (h : AnalyticAt ℝ f 0) (k : f 0=0)
    {g : ℝ → ℝ} {d : ℕ} (c : 0<d) (v : AnalyticAt ℝ g 0) (w : g 0=0)
    {B : Set (E × ℝ)} (j : ∀ᶠ t in 𝓝[>] (0:ℝ),(f (t^d),g t)∈B) : Reaches 0 B := by
  have u : AnalyticAt ℝ (fun x => f (x^d)) 0 :=
    h.comp_of_eq (f:=fun x : ℝ => x^d) (analyticAt_id.pow _) (zero_pow c.ne')
  exact ⟨_,u.prod v,by simp [zero_pow c.ne',k,w],j⟩

theorem reached_sheet (e : Reaches 0 A) (i : Along A r 0) : Reaches 0 (sheet A r) := by
  obtain ⟨f,h,k,y⟩ := e
  obtain ⟨d,c,g,v,w,j⟩ := i f h k y
  exact reached_pair h k c v w
    (j.and ((positive_power c).eventually y) |>.mono fun _ u => ⟨u.2,u.1⟩)

theorem reached_strip (e : Reaches 0 A) (i : Along A r a) (j : Along A s b)
    (p : a≤0) (q : 0≤b) (l : ∀ x∈A,r x<s x) : Reaches 0 (strip A r s) := by
  obtain ⟨f,h,k,y⟩ := e
  obtain ⟨d,c,g,v,w,u⟩ := common_lift (i f h k y) (j f h k y) p q (y.mono fun _ t => l _ t)
  exact reached_pair h k c v w
    (u.and ((positive_power c).eventually y) |>.mono fun _ t => ⟨t.2,t.1⟩)

theorem reached_stack [CompleteSpace E] {R : E → Set ℝ}
    (p : Family 0 P) (q : P 0≠0) (z : ∀ v∈Icc a b,(P 0).eval v=0 → v=0)
    (h : Box n A) (e : Reaches 0 A) (v : Moves R A)
    (l : LocalMap r A) (u : LocalMap s A) (d : ∀ x∈A,r x<s x)
    (w : ∀ y∈A,R y ⊆ Ioo (r y) (s y)) (c : ∀ y∈A,(R y).ncard=m)
    (j : ∀ y∈A,∀ t∈R y,t∈Ioo a b ∧ (P y).eval t=0)
    {α β : ℝ} (r' : Along A r α) (s' : Along A s β) (x : α≤0) (y : 0≤β) :
    Tiles (fun B => Box (n+1) B ∧ Marks R B ∧ Reaches 0 B) (strip A r s) := by
  induction m generalizing R r α with
  | zero =>
    refine Tiles.one ⟨h.gap l u d,?_,reached_strip e r' s' x y d⟩
    have k (z : E × ℝ) (b : z∈strip A r s) : z.2∉R z.1 := by
      rw [(ncard_eq_zero (v _ b.1).1).mp (c _ b.1)]
      exact notMem_empty _
    exact fun _ i _ j => iff_of_false (k _ i) (k _ j)
  | succ m ih =>
    obtain ⟨a,b,g,t⟩ := v.remove c
    have f : Along A (lowest R) 0 := along_root p q b (fun _ i => j _ i _ (a _ i).1) z
    have k : ∀ y∈A,lowest R y∈Ioo (r y) (s y) := fun _ i => w _ i (a _ i).1
    have rest := ih g b (fun _ i => (k _ i).2) (rest_in_strip a w) t
      (fun _ i _ j' => j _ i _ j'.1) f le_rfl
    rw [split_strip k]
    refine Tiles.on_or (Tiles.one ⟨h.gap l b (fun _ i => (k _ i).1),least_gap a r,
        reached_strip e r' f x le_rfl (fun _ i => (k _ i).1)⟩)
      (Tiles.on_or (Tiles.one ⟨(h.sheet b).mono (Nat.le_succ _),least_sheet a,reached_sheet e f⟩)
        ?_ (sheet_upper _ _ _)) (lower_other _ _ _ _)
    exact rest.mono fun _ sub z => ⟨z.1,least_upper sub z.2.1,z.2.2⟩

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.along_root
#print axioms ClosedSimilarity.Preparation.PitchSet.reached_stack
