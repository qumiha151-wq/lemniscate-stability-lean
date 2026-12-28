import PhaseHullFlow.DiameterDisk

/-! # From a uniform bound on the turn to a common disk -/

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

def short_turn (z : Slice P) (h : ℝ) :=
  ∀ x∈Icc (0:ℝ) P,∀ y∈Icc (0:ℝ) P,|x-y|≤2*h →
    (z.x x-z.x y)^2+(z.y x-z.y y)^2≤1

theorem align (z : Slice P) (j : A^2+B^2=1) (h : dot A B (z.x x) (z.y x)=1) :
    z.x x=A ∧ z.y x=B := by
  have m := z.unit x
  unfold dot at h
  have b : (z.x x-A)^2+(z.y x-B)^2=0 := by linarith only [m,h,j]
  constructor
  · nlinarith only [b,sq_nonneg (z.y x-B)]
  nlinarith only [b,sq_nonneg (z.x x-A)]

theorem arc (z : Slice P) (j : A^2+B^2=1) (i : x∈Icc 0 P)
    (g : dot A B (z.x x) (z.y x)=1) (l : 0<h) (k : 2*h≤P)
    (u : short_turn z h) (r₀ : ∀ y∈Icc 0 P,r≤1/z.u y^2) :
    ∃ a≥0,a+2*h≤P ∧ ∀ y∈Icc a (a+2*h),r/2≤along A B (z.tangent z.x) (z.tangent z.y) y := by
  let a := min x (P-2*h)
  have b : 0≤a := le_min i.1 (sub_nonneg.mpr k)
  have d := min_le_right x (P-2*h)
  have e : a+2*h≤P := by unfold a;linarith only [d]
  have m : x∈Icc a (a+2*h) := by
    refine ⟨min_le_left _ _,?_⟩
    unfold a
    rcases le_total x (P-2*h) with f|f
    · rw [min_eq_left f];linarith only [l]
    rw [min_eq_right f];linarith only [i.2]
  refine ⟨a,b,e,?_⟩
  intro y v
  have c : y∈Icc 0 P := ⟨b.trans v.1,v.2.trans e⟩
  have t := u _ i _ c (by rw [abs_le];constructor <;> linarith only [m.1,m.2,v.1,v.2])
  obtain ⟨o,p⟩ := align z j g
  rw [o,p] at t
  have q : 1/2≤A*z.x y+B*z.y y := by linarith only [t,j,z.unit y]
  refine (div_le_div_of_nonneg_right (r₀ _ c) (by norm_num : (0:ℝ)≤2)).trans ?_
  change _ ≤ A*(z.x y/z.u y^2)+B*(z.y y/z.u y^2)
  have f := z.positive y
  field_simp
  linarith only [q]
end Disk

end

/-! ## Integrating the aligned tangent on a regular slice -/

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

def span (P : ℝ) (f g : ℝ → ℝ) (A B : ℝ) :=
  peak P (along A B f g)+peak P (along (-A) (-B) f g)

theorem variation (i : AbsolutelyContinuousOnInterval f 0 P)
    (j : AbsolutelyContinuousOnInterval g 0 P) (v : 0<h) (l : 0≤a) (q : a+2*h≤P)
    (k : ∀ᵐ x,x∈uIoc 0 P → x∈Icc a (a+2*h) → r/2≤deriv (along A B f g) x) :
    h*r≤span P f g A B := by
  have m : a<a+2*h := by linarith
  have p : 0<P := l.trans_lt (m.trans_le q)
  have y := along_ac A B i j
  have o := y.mono (show uIcc a (a+2*h) ⊆ uIcc 0 P by
    rw [uIcc_of_le m.le,uIcc_of_le p.le];exact Icc_subset_Icc l q)
  have d : (∫ _ in a..a+2*h,r/2)≤∫ x in a..a+2*h,deriv (along A B f g) x := by
    apply intervalIntegral.integral_mono_ae_restrict m.le intervalIntegrable_const
      o.intervalIntegrable_deriv
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae k,ae_restrict_mem measurableSet_Ioo] with x w z
    exact w (by rw [uIoc_of_le p.le];exact ⟨l.trans_lt z.1,z.2.le.trans q⟩) (Ioo_subset_Icc_self z)
  rw [intervalIntegral.integral_const,smul_eq_mul,o.integral_deriv_eq_sub] at d
  obtain ⟨_,_,_,b⟩ := peak_max p y.continuousOn
  obtain ⟨_,_,_,c⟩ := peak_max p (along_ac (-A) (-B) i j).continuousOn
  have u := c a ⟨l,m.le.trans q⟩
  rw [show along (-A) (-B) f g a= -along A B f g a by unfold along dot;ring] at u
  unfold span
  linarith only [b _ ⟨l.trans m.le,q⟩,u,d]

theorem width_aligned (m : Motion a b β G D N Z X Y) (i : t∈G) (j : A^2+B^2=1)
    (g : dot A B ((Z t).x x) ((Z t).y x)=1) (v : x∈Icc 0 P)
    (l : 0<h) (k : 2*h≤P) (u : short_turn (Z t) h) (r₀ : ∀ y∈Icc 0 P,r≤1/(Z t).u y^2) :
    h*r≤span P (X t) (Y t) A B := by
  obtain ⟨d,y,p,z⟩ := arc _ j v g l k u r₀
  have w := Ioo_subset_Icc_self (m.clock.good i)
  apply variation (m.first.spatial _ w) (m.second.spatial _ w) l y p
  filter_upwards [project_slope m A B i] with x q f b
  unfold projected at q
  rw [q f]
  exact z _ b
end Disk

end

/-! ## Width in both signs of a projected direction -/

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

theorem phase_width (m : Motion a b β G D N Z X Y) (i : t∈G) (j : A^2+B^2=1)
    (l : 0<h) (k : 2*h≤P) (u : short_turn (Z t) h) (r₀ : ∀ y∈Icc 0 P,r≤1/(Z t).u y^2) :
    h*r≤span P (X t) (Y t) A B := by
  obtain ⟨x,v,g⟩ := axis_parallel (Z t) j
  rcases (abs_eq zero_le_one).mp g with e|e
  · exact width_aligned m i j e v l k u r₀
  have p : (-A)^2+(-B)^2=1 := by simpa using j
  have y : dot (-A) (-B) ((Z t).x x) ((Z t).y x)=1 := by
    unfold dot at *
    linarith only [e]
  have z := width_aligned m i p y v l k u r₀
  rw [span,neg_neg,neg_neg,add_comm] at z
  exact z
end Disk

end

/-! ## Passing the width to the last clock value over zero -/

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

def near_start (Z : ℝ → Slice P) (G : Set ℝ) (h r : ℝ) :=
  ∃ δ>0,∀ t∈G,t<δ → short_turn (Z t) h ∧ ∀ y∈Icc 0 P,r≤1/(Z t).u y^2

theorem first_trace (e : Ends T a b τ)
    (u : Selection T τ ρ) (m : ∀ᵐ t,t∈Ioo 0 T → t∈G) (l : 0<δ)
    (z : Continuous f) (q : ∀ t∈G,t∈Ioo 0 T → t<δ → w≤f (ρ t)) : w≤f a := by
  by_contra! p
  obtain ⟨ε,i,r⟩ := Metric.eventually_nhds_iff.mp (z.continuousAt.eventually (gt_mem_nhds p))
  obtain ⟨x,y,k⟩ := exists_between (lt_min e.ordered (show a<a+ε by linarith))
  have t : x∈Ioo a b := ⟨y,k.trans_le (min_le_left _ _)⟩
  rw [e.live] at t
  have h : 0<min (τ x) δ := lt_min t.2.1 l
  have g := (min_le_left (τ x) δ).trans t.2.2.le
  obtain ⟨s,j,d,n⟩ := good_between m le_rfl g h
  have b : s∈Ioo 0 T := ⟨d,n.trans_le g⟩
  have y' := Ioo_subset_Icc_self b
  have k₀ : ρ s<x := u.lt y' t.1 (n.trans_le (min_le_left _ _))
  have k₁ : a<ρ s := lt_of_not_ge fun v => d.not_ge
    ((u.right s y').symm.trans_le ((e.scale.ordered (u.val s) e.first v).trans_eq e.start))
  have o : dist (ρ s) a<ε := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr k₁)]
    linarith only [k₀,k.trans_le (min_le_right _ _)]
  exact (r o).not_ge (q _ j b (n.trans_le (min_le_right _ _)))
end Disk

end

/-! ## A disk from a tangent estimate near zero -/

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

variable (prof : Profile u₁ P τ m₁ X Y) (law : Distribution u₁ τ m₁ ν)
    (run : PhysicalPhase ps P K H τ m₁ ρ (inPhase m₁ τ ν X Y X)
      (inPhase m₁ τ ν X Y Y) W₁ W₂ Z)
    (e : Ends T a b τ) (dir : A^2+B^2=1)

include prof law run

theorem phase_disk (l : 0<h) (k : 2*h≤P) (p : 0<r)
    (n : near_start Z (days 0 T K H τ m₁ ρ (inPhase m₁ τ ν X Y X) (inPhase m₁ τ ν X Y Y) Z) h r) :
    ∀ᶠ n in atTop,common (ps n) (h*r/12) := by
  obtain ⟨a,b,e⟩ := choose_ends prof.clock.scale
  obtain ⟨δ,i,g⟩ := n
  apply transfer_disk prof law run e _ (by positivity : 0<h*r/12)
  rw [show 2*(h*r/12)=h*r/6 by ring]
  apply from_width prof (mul_pos l p)
  intro A B dir
  let U := inPhase m₁ τ ν X Y
  let G := days 0 T K H τ m₁ ρ (U X) (U Y) Z
  have m : ∀ᵐ t,t∈Ioo 0 T → t∈G := run.rows.mono (fun _ z t => ⟨t,z t⟩)
  apply first_trace (f:=fun s => width X Y s A B) e run.select m i
    ((support_ct prof A B).add (support_ct prof (-A) (-B)))
  intro t j v d
  obtain ⟨u,r,s⟩ := exists_between v.1
  obtain ⟨w,x,y⟩ := exists_between v.2
  have b := run.on_interval ⟨r,s.trans v.2⟩ ⟨v.1.trans x,y⟩ (s.trans x)
  have f : t∈days u w K H τ m₁ ρ (U X) (U Y) Z := ⟨⟨s,x⟩,j.2⟩
  have o := run.select.within v
  rw [width,←phase_peak prof law o,←phase_peak prof law o]
  have z := phase_width b.motion f dir l k (g t j d).1 (g t j d).2
  exact z
end Disk

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Disk.align
#print axioms MigrationGeometry.PhaseHulls.Disk.arc
#print axioms MigrationGeometry.PhaseHulls.Disk.variation
#print axioms MigrationGeometry.PhaseHulls.Disk.width_aligned
#print axioms MigrationGeometry.PhaseHulls.Disk.phase_width
#print axioms MigrationGeometry.PhaseHulls.Disk.first_trace
#print axioms MigrationGeometry.PhaseHulls.Disk.phase_disk
