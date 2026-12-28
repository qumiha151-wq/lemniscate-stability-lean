import PhaseHullFlow.PhysicalSupport

/-! # Strict support comparison including the initial and terminal phase traces -/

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

/-- Last clock value at physical time zero, first one at the final time. -/
structure Ends (T a b : ℝ) (τ : ℝ → ℝ) : Prop where
  scale : Phase.Transport.Scale T τ
  first : a∈Icc 0 1
  last : b∈Icc 0 1
  start : τ a=0
  stop : τ b=T
  live : Ioo a b=inside T τ

theorem choose_ends (g : Phase.Transport.Scale T τ) : ∃ a b,Ends T a b τ := by
  have y (k : ℝ) : IsCompact {s | s∈Icc (0:ℝ) 1 ∧ τ s=k} :=
    isCompact_Icc.of_isClosed_subset (g.cont.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x:=k))) inter_subset_left
  obtain ⟨x,⟨u,i⟩,v⟩ := (y 0).exists_isMaxOn ⟨0,⟨le_rfl,zero_le_one⟩,g.start⟩ continuousOn_id
  obtain ⟨z,⟨l,j⟩,w⟩ := (y T).exists_isMinOn ⟨1,⟨zero_le_one,le_rfl⟩,g.finish⟩ continuousOn_id
  refine ⟨x,z,g,u,l,i,j,?_⟩
  ext s
  constructor
  · intro h
    have a := Icc_subset_Icc u.1 l.2 (Ioo_subset_Icc_self h)
    exact ⟨a,lt_of_le_of_ne (i.symm.trans_le (g.ordered u a h.1.le))
      (fun m => h.1.not_ge (v (show s∈{s | s∈Icc (0:ℝ) 1 ∧ τ s=0} from ⟨a,m.symm⟩))),
      lt_of_le_of_ne ((g.ordered a l h.2.le).trans_eq j)
        (fun m => h.2.not_ge (w (show s∈{s | s∈Icc (0:ℝ) 1 ∧ τ s=T} from ⟨a,m⟩)))⟩
  intro h
  exact ⟨lt_of_not_ge (fun r => h.2.1.not_ge ((g.ordered h.1 u r).trans_eq i)),
    lt_of_not_ge (fun r => h.2.2.not_ge (j.symm.trans_le (g.ordered l h.1 r)))⟩

namespace Ends
variable (e : Ends T a b τ)
include e

theorem ordered : a<b :=
  lt_of_not_ge fun u => e.scale.span.not_ge
    (e.stop.symm.trans_le ((e.scale.ordered e.last e.first u).trans_eq e.start))

theorem before (i : s∈Icc 0 a) : τ s=0 := by
  have j : s∈Icc 0 1 := ⟨i.1,i.2.trans e.first.2⟩
  exact ((e.scale.ordered j e.first i.2).trans_eq e.start).antisymm
    (e.scale.start.symm.trans_le (e.scale.ordered ⟨le_rfl,zero_le_one⟩ j i.1))

theorem after (i : s∈Icc b 1) : τ s=T := by
  have j : s∈Icc 0 1 := ⟨e.last.1.trans i.1,i.2⟩
  exact ((e.scale.ordered j ⟨zero_le_one,le_rfl⟩ i.2).trans_eq e.scale.finish).antisymm
    (e.stop.symm.trans_le (e.scale.ordered e.last j i.1))

theorem strict (v : StrictMonoOn τ (inside T τ)) : StrictMonoOn τ (Icc a b) := by
  rw [←e.live] at v
  intro s h t j k
  have f : ∀ x∈Ioo a b,τ x∈Ioo 0 T := fun _ w => (show _∈inside T τ by rwa [←e.live]).2
  rcases h.1.eq_or_lt with g|g
  · subst s
    rw [e.start]
    rcases j.2.eq_or_lt with r|r
    · rw [r,e.stop];exact e.scale.span
    exact (f _ ⟨k,r⟩).1
  rcases j.2.eq_or_lt with r|r
  · subst t;rw [e.stop];exact (f _ ⟨g,k⟩).2
  exact v ⟨g,k.trans r⟩ ⟨g.trans k,r⟩ k
end Ends

end

/-! ## The support function in both parametrizations -/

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

theorem period_peak (p : 0<P) (u : Function.Periodic f P) :
    peak P f=sSup (range f) := by
  unfold peak
  apply congrArg sSup
  apply Subset.antisymm (image_subset_range _ _)
  rintro _ ⟨y,rfl⟩
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico p y 0
  rw [zero_add] at h
  exact ⟨_,Ico_subset_Icc_self h,u.sub_zsmul_eq n⟩

def supportAt (X Y : ℝ → ℝ → ℝ) (A B s : ℝ) :=
  peak 1 (projected A B (lift X) (lift Y) s)

theorem support_ct (v : Profile u₁ P τ m₁ X Y) (A B : ℝ) :
    Continuous (supportAt X Y A B) := by
  exact isCompact_Icc.continuous_sSup (f:=projected A B (lift X) (lift Y))
    ((continuous_const.mul (joint v.one)).add (continuous_const.mul (joint v.two)))

theorem phase_peak (v : Profile u₁ P τ m₁ X Y) (p : Distribution u₁ τ m₁ ν)
    (h : s∈inside T τ) (A B : ℝ) :
    let U := inPhase m₁ τ ν X Y
    peak P (projected A B (U X) (U Y) s) = supportAt X Y A B s := by
  intro U
  obtain ⟨r,l,q,_⟩ := reparametrize v p h
  have k : Function.Periodic (projected A B (U X) (U Y) s) P := by
    intro x;unfold projected along
    exact congrArg₂ (dot A B) (l x) (q x)
  have w : Function.Periodic (projected A B (lift X) (lift Y) s) 1 :=
    fun x => congrArg₂ (dot A B) (period X s x) (period Y s x)
  rw [supportAt,period_peak v.positive k,period_peak zero_lt_one w]
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (scale_gauge v p h).onto x
    exact ⟨y,congrArg₂ (dot A B) (r y).1.symm (r y).2.symm⟩
  rintro ⟨y,rfl⟩
  exact ⟨potential m₁ τ ν X Y s y,congrArg₂ (dot A B) (r y).1 (r y).2⟩

end

/-! ## Strict support inequalities extend across excluded times -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

/-- An order known on a dense set of clock values extends to the two traces. -/
theorem strict_dense (g : Continuous f)
    (p : ∀ x∈Icc a b,∀ y∈Icc a b,x<y → ∃ u∈G,x<u ∧ u<y)
    (h : StrictMonoOn f G) : StrictMonoOn f (Icc a b) := by
  have monotone : MonotoneOn f (Icc a b) := by
    intro x i y j r
    rcases r.eq_or_lt with r|r
    · exact le_of_eq (congrArg f r)
    by_contra! z
    obtain ⟨c,d,e⟩ := exists_between z
    obtain ⟨w,u,v⟩ := exists_between r
    have u₁ : w∈Icc a b := ⟨i.1.trans u.le,v.le.trans j.2⟩
    have m := (g.continuousAt.eventually (lt_mem_nhds e))
    have n := (g.continuousAt.eventually (gt_mem_nhds d))
    obtain ⟨δ,k,l⟩ := Metric.eventually_nhds_iff.mp m
    obtain ⟨ε,q,o⟩ := Metric.eventually_nhds_iff.mp n
    have U : x<min w (x+δ) := lt_min u (by linarith)
    have V : max w (y-ε)<y := max_lt v (by linarith)
    obtain ⟨s,j₁,s₁,s₂⟩ := p x i _ ⟨i.1.trans U.le,(min_le_left _ _).trans u₁.2⟩ U
    obtain ⟨t,j₂,t₁,t₂⟩ := p _ ⟨u₁.1.trans (le_max_left _ _),V.le.trans j.2⟩ _ j V
    have sx : c<f s := l (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr s₁)]
                             linarith only [s₂.trans_le (min_le_right _ _)])
    have ty : f t<c := o (by rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr t₂)]
                             linarith only [lt_of_le_of_lt (le_max_right _ _) t₁])
    exact (h j₁ j₂ ((s₂.trans_le (min_le_left _ _)).trans ((le_max_left _ _).trans_lt t₁))).not_ge
      (ty.trans sx).le
  intro x i y j r
  obtain ⟨s,u,v,w⟩ := p x i y j r
  have a' : s∈Icc a b := ⟨i.1.trans v.le,w.le.trans j.2⟩
  obtain ⟨t,g,l,m⟩ := p s a' y j w
  have b' : t∈Icc a b := ⟨a'.1.trans l.le,m.le.trans j.2⟩
  exact lt_of_le_of_lt (monotone i a' v.le) ((h u g l).trans_le (monotone b' j m.le))

end

/-! ## Support comparison up to both traces in the limiting clock -/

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

theorem good_between (h : ∀ᵐ r,r∈Ioo 0 T → r∈G) (i : 0≤s) (j : t≤T) (p : s<t) :
    ∃ r∈G,s<r ∧ r<t := by
  obtain ⟨y,q,r⟩ := ((show ∃ᵐ x,x∈Ioo s t from by
    rw [frequently_ae_iff]
    simpa only [Set.ofPred_mem_eq,Real.volume_Ioo] using
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr p)).ne').and_eventually h).exists
  exact ⟨y,r (Ioo_subset_Ioo i j q),q⟩

theorem core_transfer (e : Ends T a b τ) (z : Selection T τ ρ)
    (u : StrictMonoOn τ (inside T τ)) (h : ∀ᵐ r,r∈Ioo 0 T → r∈G)
    (g : Continuous f) (q : StrictMonoOn (fun t => f (ρ t)) (G∩Ioo 0 T)) :
    StrictMonoOn f (Icc a b) := by
  let R := ρ '' (G∩Ioo 0 T)
  have l : Icc a b⊆Icc (0:ℝ) 1 := Icc_subset_Icc e.first.1 e.last.2
  apply strict_dense (G:=R) g
  · intro x i y j r
    have L := (e.strict u) i j r
    have D := e.start.symm.trans_le (z.scale.ordered e.first (l i) i.1)
    have E := (z.scale.ordered (l j) e.last j.2).trans_eq e.stop
    obtain ⟨v,w,m,n⟩ := good_between h D E L
    have W : v∈Ioo 0 T := ⟨D.trans_lt m,n.trans_le E⟩
    have U := Ioo_subset_Icc_self W
    refine ⟨ρ v,⟨v,⟨w,W⟩,rfl⟩,?_,z.lt U (l j) n⟩
    exact lt_of_not_ge fun o => m.not_ge ((z.right v U).symm.trans_le
      (z.scale.ordered (z.val v) (l i) o))
  rintro _ ⟨x,k,rfl⟩ _ ⟨y,l,rfl⟩ m
  exact q k l (lt_of_not_ge (fun w => m.not_ge (z.mono w)))

theorem trace_strict (v : Profile u₁ P τ m₁ X Y) (p : Distribution u₁ τ m₁ ν)
    (i : PhysicalPhase ps P K H τ m₁ ρ (inPhase m₁ τ ν X Y X)
      (inPhase m₁ τ ν X Y Y) W₁ W₂ Z)
    (e : Ends T a b τ) (h : A^2+B^2=1) :
    StrictMonoOn (supportAt X Y A B) (Icc a b) := by
  let U := inPhase m₁ τ ν X Y
  let G := days 0 T K H τ m₁ ρ (U X) (U Y) Z
  have m : ∀ᵐ r,r∈Ioo 0 T → r∈G := i.rows.mono fun _ l t => ⟨t,l t⟩
  apply core_transfer e i.select i.strict m (support_ct v _ _)
  intro s j t l r
  change supportAt X Y A B (ρ s)<supportAt X Y A B (ρ t)
  rw [←phase_peak v p (i.select.within j.2),←phase_peak v p (i.select.within l.2)]
  exact regular_strict i h j.1 l.1 r

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.choose_ends
#print axioms MigrationGeometry.PhaseHulls.Ends.strict
#print axioms MigrationGeometry.PhaseHulls.support_ct
#print axioms MigrationGeometry.PhaseHulls.phase_peak
#print axioms MigrationGeometry.PhaseHulls.strict_dense
#print axioms MigrationGeometry.PhaseHulls.core_transfer
#print axioms MigrationGeometry.PhaseHulls.trace_strict
