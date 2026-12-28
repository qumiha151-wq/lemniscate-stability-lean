import PhaseHullFlow.StoppedSupport

/-! # Closed convex hulls in the original coordinates -/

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

theorem normal_form (f : ℂ →L[ℝ] ℝ) (z : ℂ) :
    f z=dot (f 1) (f Complex.I) z.re z.im := by
  have i : z.re • (1:ℂ) + z.im • Complex.I=z := by
    simpa only [Complex.real_smul,mul_one] using z.re_add_im
  calc
    f z = f (z.re • (1:ℂ) + z.im • Complex.I) := congrArg f i.symm
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];unfold dot;ring

theorem separated (p₀ : R₁.Nonempty) (h : z₀∉closedConvexHull ℝ R₁) :
    ∃ A B,∃ j : A^2+B^2=1,∀ x∈R₁,(axis j).L x<(axis j).L z₀ := by
  obtain ⟨f,u,w,k⟩ := geometric_hahn_banach_closed_point convex_closedConvexHull
    isClosed_closedConvexHull h
  let a := f 1
  let b := f Complex.I
  let r := √(a^2+b^2)
  have m : 0<a^2+b^2 := by
    by_contra! e
    obtain ⟨x,y⟩ := p₀
    have t := (w x (subset_closedConvexHull y)).trans k
    rw [normal_form f x,normal_form f z₀] at t
    have v : a=0 := by nlinarith only [e,sq_nonneg b]
    have j : b=0 := by nlinarith only [e,sq_nonneg a]
    change dot a b _ _ < dot a b _ _ at t
    simp [dot,v,j] at t
  have l : 0<r := Real.sqrt_pos.mpr m
  have q : (a/r)^2+(b/r)^2=1 := by
    rw [div_pow,div_pow,←add_div,show r^2=_ from Real.sq_sqrt m.le,div_self m.ne']
  refine ⟨_,_,q,?_⟩
  have g (x : ℂ) : (axis q).L x=f x/r := by
    rw [normal_form f x]
    change dot (a/r) (b/r) x.re x.im = dot a b x.re x.im /r
    unfold dot;ring
  intro x y
  rw [g,g]
  exact div_lt_div_of_pos_right ((w x (subset_closedConvexHull y)).trans k) l
end Disk

end

/-! ## Support and closed convex hull in the original coordinates -/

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

def hull (p : Flow T K M) (t : ℝ) := closedConvexHull ℝ (range (p.shape.position t))

def height (p : Flow T K M) (J : Projection) (t : ℝ) := sSup (range (Geometry.point p J t))

def center (p : Flow T K M) (z : ℂ) := p.shape.position 0 0 + K • z

def common (p : Flow T K M) (r : ℝ) :=
  ∃ z : ℂ,∀ t∈Icc 0 T,Metric.closedBall z (r*K) ⊆ hull p t

def margin (p : Flow T K M) (s t r : ℝ) :=
  hull p s + Metric.closedBall (0:ℂ) (r*K) ⊆ hull p t

theorem param (a : SmoothStart p) (J : Projection) (i : s∈Icc 0 1) :
    height p J (p.phys s)=peak 1 (curve p (positionExt a J) s) := by
  rw [height,curve_range a _ i]
  rfl

theorem attained (a : SmoothStart p) (J : Projection) (i : t∈Icc 0 T) :
    ∃ x,Geometry.point p J t x=height p J t ∧ ∀ y,Geometry.point p J t y≤height p J t := by
  rw [←p.left i,param a J (p.range i)]
  obtain ⟨x,j,w,h⟩ := peak_max zero_lt_one (read_cont a J (p.range i)).continuousOn
  obtain ⟨u,m⟩ := (curve_range a J (p.range i)).superset (mem_image_of_mem _ j)
  refine ⟨u,m.trans w,?_⟩
  intro y
  obtain ⟨z,l,r⟩ := (curve_range a J (p.range i)).subset (mem_range_self y)
  exact r.symm.trans_le (h z l)

theorem point_eq (p : Flow T K M) (J : Projection) (i : t∈Icc 0 T) (x : ℝ) :
    Geometry.point p J t x=(J.L (p.shape.position t x)-J.L (p.shape.position 0 0))/K := by
  change (J.L (p.shape.position (max 0 t) x)-_)/K=_
  rw [max_eq_right i.1]

theorem hull_bound (a : SmoothStart p) (J : Projection) (i : t∈Icc 0 T)
    (j : z₀∈hull p t) : J.L z₀≤J.L (p.shape.position 0 0)+height p J t*K := by
  let r := J.L (p.shape.position 0 0)+height p J t*K
  have v : Convex ℝ {z | J.L z≤r} :=
    convex_halfSpace_le (f:=J.L) ⟨map_add J.L,map_smul J.L⟩ r
  refine closedConvexHull_min ?_ v (isClosed_le J.L.continuous continuous_const) j
  rintro _ ⟨x,rfl⟩
  obtain ⟨_,_,h⟩ := attained a J i
  have l := h x
  rw [point_eq p J i,div_le_iff₀ p.zoom] at l
  change _ ≤ J.L (p.shape.position 0 0)+height p J t*K
  linarith only [l]
end Disk

end

/-! ## Original-scale inclusion from simultaneous support inequalities -/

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

theorem member (a : SmoothStart p) (i : t∈Icc 0 T)
    (h : ∀ A B,∀ j : A^2+B^2=1,(axis j).L z₀≤
      (axis j).L (p.shape.position 0 0)+height p (axis j) t*K) : z₀∈hull p t := by
  by_contra l
  obtain ⟨A,B,j,m⟩ := separated (range_nonempty _) l
  obtain ⟨x,u,_⟩ := attained a (axis j) i
  rw [point_eq p _ i,div_eq_iff p.zoom.ne'] at u
  have y := m _ (mem_range_self x)
  linarith only [u,h A B j,y]

theorem of_disk (a : SmoothStart p)
    (h : ∀ t∈Icc 0 T,∀ A B,∀ j : A^2+B^2=1,(axis j).L z₀+r≤height p (axis j) t) :
    common p r := by
  refine ⟨center p z₀,?_⟩
  intro t i w b
  apply member a i
  intro A B j
  have y := (le_abs_self _).trans ((axis j).bd (w-center p z₀))
  rw [center,map_sub,map_add,map_smul,smul_eq_mul] at y
  rw [Metric.mem_closedBall,dist_eq_norm,center] at b
  linarith only [mul_le_mul_of_nonneg_right (h t i A B j) p.zoom.le,y,b]

theorem of_gap (a : SmoothStart p) (i : s∈Icc 0 T) (j : t∈Icc 0 T)
    (h : ∀ A B,∀ v : A^2+B^2=1,height p (axis v) s+r≤height p (axis v) t) :
    margin p s t r := by
  rw [margin,Set.add_subset_iff]
  intro z k w b
  apply member a j
  intro A B v
  rw [map_add]
  have y := (le_abs_self _).trans ((axis v).bd w)
  rw [Metric.mem_closedBall,dist_zero_right] at b
  linarith only [hull_bound a (axis v) i k,mul_le_mul_of_nonneg_right (h A B v) p.zoom.le,y,b]
end Disk

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Disk.normal_form
#print axioms MigrationGeometry.PhaseHulls.Disk.separated
#print axioms MigrationGeometry.PhaseHulls.Disk.param
#print axioms MigrationGeometry.PhaseHulls.Disk.attained
#print axioms MigrationGeometry.PhaseHulls.Disk.point_eq
#print axioms MigrationGeometry.PhaseHulls.Disk.hull_bound
#print axioms MigrationGeometry.PhaseHulls.Disk.member
#print axioms MigrationGeometry.PhaseHulls.Disk.of_disk
#print axioms MigrationGeometry.PhaseHulls.Disk.of_gap
