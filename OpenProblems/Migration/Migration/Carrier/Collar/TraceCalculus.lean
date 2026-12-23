import Migration.Carrier.Collar.InitialCollar

/-! # The chain rule for time derivatives with smooth spatial traces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Collar

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
open ArcGauge Smoothing
variable {W : ℕ → ℝ → ℝ → E}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : ℝ → ℝ → F} {u v : ℝ → ℝ → ℝ}

/-- Iterated time derivatives on the open interval with smooth spatial
traces up to both ends. Values off the interval need only witness continuity. -/
def RightJets (h : ℝ) : ℕ → (ℝ → ℝ → E) → Prop
  | 0, X => Spatial X
  | j+1, X => Spatial X ∧ ∃ Y, Rate h X Y ∧ RightJets h j Y

namespace RightJets

theorem spatial (p : RightJets h j X) : Spatial X := by
  cases j with
  | zero => exact p
  | succ j => exact p.1

theorem gain (s : Spatial X) (r : Rate h X Y) (p : RightJets h j Y) :
    RightJets h (j+1) X := ⟨s,Y,r,p⟩

theorem lower (p : RightJets h (j+1) X) : RightJets h j X := by
  induction j generalizing X with
  | zero => exact p.spatial
  | succ j ih =>
    obtain ⟨s,Y,d,q⟩ := p
    exact gain s d (ih q)

theorem replace (d : RightJets h j X) (s : Spatial Y)
    (e : ∀ t ∈ Ioo 0 h, Y t = X t) : RightJets h j Y := by
  cases j with
  | zero => exact s
  | succ j =>
    obtain ⟨_,Z,v,w⟩ := d
    refine gain s ?_ w
    intro t it x
    apply (v t it x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds it] with u i
    exact congrFun (e u i) x

theorem differentiate (p : RightJets h (j+1) X) (s : Spatial Y)
    (v : Rate h X Y) : RightJets h j Y := by
  obtain ⟨_,Z,d,c⟩ := p
  exact c.replace s fun t i => funext fun x => (v t i x).unique (d t i x)

/-- Differentiation loses no spatial regularity in the input class. -/
theorem sequence (p : ∀ j, RightJets h j X) :
    ∃ W : ℕ → ℝ → ℝ → E, W 0 = X ∧ Tower h W := by
  let D := {Z : ℝ → ℝ → E // ∀ j, RightJets h j Z}
  have go (Z : D) : ∃ U : D, Rate h Z.val U.val := by
    obtain ⟨_,U,v,s⟩ := Z.property 1
    exact ⟨⟨U,fun j => (Z.property (j+1)).differentiate s v⟩,v⟩
  choose step d using go
  let w : ℕ → D := Nat.rec ⟨X,p⟩ (fun _ => step)
  exact ⟨fun j => (w j).val,rfl,fun j => ((w j).property 0).spatial,fun j => d (w j)⟩

theorem pair (p : RightJets h j X) (d : RightJets h j Z) :
    RightJets h j (fun t x => (X t x,Z t x)) := by
  induction j generalizing X Z with
  | zero => exact fun a b k => (p.spatial a b k).pair (d.spatial a b k)
  | succ j ih =>
    obtain ⟨sx,U,dx,q⟩ := p
    obtain ⟨sz,V,dz,r⟩ := d
    exact gain (fun a b k => (sx a b k).pair (sz a b k))
      (fun t i x => (dx t i x).prodMk (dz t i x)) (ih q r)

end RightJets

end

/-! ## Calculus on smooth traces by the first derivative chain rule -/

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
open ArcGauge Smoothing
variable {W : ℕ → ℝ → ℝ → E}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : ℝ → ℝ → F} {u v : ℝ → ℝ → ℝ}

theorem Spatial.map (p : Spatial X) (f : E → F)
    (s : ∀ t x, ContDiffAt ℝ ∞ f (X t x)) : Spatial (fun t x => f (X t x)) :=
  fun a b j => (p a b j).map fun t _ x => (s t x).of_le (WithTop.coe_le_coe.mpr le_top)

namespace RightJets

/-- Repeated chain rule by adjoining the derivative as a second argument. -/
theorem map (p : RightJets h j X) (f : E → F)
    (s : ∀ t x, ContDiffAt ℝ ∞ f (X t x)) : RightJets h j (fun t x => f (X t x)) := by
  induction j generalizing E with
  | zero => exact p.spatial.map f s
  | succ j ih =>
    obtain ⟨Y,d,q⟩ := p.2
    let J := fun z : E × E => fderiv ℝ f z.1 z.2
    have smooth (t x : ℝ) : ContDiffAt ℝ ∞ J (X t x,Y t x) := by
      have w := (s t x).fderiv_right (m:=∞) (by simp)
      exact (w.comp (X t x,Y t x) contDiffAt_fst).clm_apply contDiffAt_snd
    apply gain (p.spatial.map f s) _ (ih (p.lower.pair q) J smooth)
    exact fun t i x => ((s t x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (d t i x)

theorem const (h : ℝ) (j : ℕ) (v : E) : RightJets h j (fun _ _ => v) := by
  have c (v : E) : Spatial (fun _ _ => v) :=
    fun _ _ _ => slab_fixed (v:=fun _ => v) continuous_const
  induction j generalizing v with
  | zero => exact c v
  | succ j ih => exact gain (c v) (fun t _ _ => hasDerivAt_const t v) (ih 0)

theorem add (p : RightJets h j X) (q : RightJets h j Y) :
    RightJets h j (fun t x => X t x + Y t x) :=
  (p.pair q).map (fun z => z.1+z.2) fun _ _ => contDiffAt_fst.add contDiffAt_snd

theorem sub (p : RightJets h j X) (q : RightJets h j Y) :
    RightJets h j (fun t x => X t x - Y t x) :=
  (p.pair q).map (fun z => z.1-z.2) fun _ _ => contDiffAt_fst.sub contDiffAt_snd

theorem smul (p : RightJets h j u) (q : RightJets h j X) :
    RightJets h j (fun t x => u t x • X t x) :=
  (p.pair q).map (fun z => z.1 • z.2) fun _ _ => contDiffAt_fst.smul contDiffAt_snd

theorem mul (p : RightJets h j u) (q : RightJets h j v) :
    RightJets h j (fun t x => u t x * v t x) := p.smul q

theorem pow (p : RightJets h j u) (k : ℕ) :
    RightJets h j (fun t x => u t x ^ k) :=
  p.map (fun v => v^k) fun _ _ => contDiffAt_id.pow k

theorem inv (p : RightJets h j u) (z : ∀ t x, u t x ≠ 0) :
    RightJets h j (fun t x => (u t x)⁻¹) :=
  p.map (fun v => v⁻¹) fun t x => contDiffAt_id.inv (z t x)

theorem neg (p : RightJets h j X) : RightJets h j (fun t x => -X t x) :=
  p.map Neg.neg fun _ _ => contDiffAt_id.neg

theorem div_const (p : RightJets h j u) (c : ℝ) :
    RightJets h j (fun t x => u t x / c) :=
  p.map (fun v => v/c) fun _ _ => contDiffAt_id.div_const c

end RightJets

end

end Collar

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Collar.RightJets.sequence
#print axioms MigrationGeometry.Carrier.Collar.RightJets.pair
#print axioms MigrationGeometry.Carrier.Collar.RightJets.map
