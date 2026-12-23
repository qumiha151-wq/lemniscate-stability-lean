import Migration.Carrier.NormalFlow.Characteristics

/-! # Characteristics with continuous time dependence and smooth spatial jets -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

/-- All spatial derivatives through order j are continuous jointly,
with no assertion about time derivatives. -/
def SpaceOrder (j : ℕ) (W : ℝ → ℝ → E) := ∀ a b, Slab a b j W

omit [NormedSpace ℝ E] in
theorem limit_strip (k : Continuous (Function.uncurry W)) (a b : ℝ) :
    Continuous (family a b W) :=
  k.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem SpaceOrder.cont (h : SpaceOrder j W) : Continuous (Function.uncurry W) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have l : (z.2,z.1) ∈ strip (z.1-1) (z.1+1) :=
    ⟨mem_univ _,sub_one_lt _,lt_add_one _⟩
  exact ((rows_cont (h _ _).cont).continuousAt (open_strip.mem_nhds l)).comp
    (f:=fun x : ℝ × ℝ => (x.2,x.1)) (continuousAt_snd.prodMk continuousAt_fst)

theorem SpaceOrder.slice (h : SpaceOrder j W) (t : ℝ) : ContDiff ℝ j (W t) :=
  (h t t).slices _ ⟨le_rfl,le_rfl⟩

theorem SpaceOrder.lower (h : SpaceOrder j W) (d : i ≤ j) :
    SpaceOrder i W := fun a b => (h a b).lower d

theorem SpaceOrder.partial (h : SpaceOrder (j+1) W) :
    SpaceOrder j (fun t => deriv (W t)) := fun a b => (h a b).partial

theorem SpaceOrder.d (h : SpaceOrder (j+1) W) (t x : ℝ) :
    HasDerivAt (W t) (deriv (W t) x) x := (h t t).d ⟨le_rfl,le_rfl⟩ x

theorem SpaceOrder.read (h : SpaceOrder j W) (d : SpaceOrder j q) :
    SpaceOrder j (fun t x => W t (q t x)) := fun a b => (h a b).reindex (d a b)

theorem SpaceOrder.map (k : SpaceOrder j W) {H : E → F}
    (d : ∀ t x, ContDiffAt ℝ j H (W t x)) :
    SpaceOrder j (fun t x => H (W t x)) := fun a b => (k a b).map (fun t _ => d t)

theorem SpaceOrder.pair (k : SpaceOrder j W) (h : SpaceOrder j G) :
    SpaceOrder j (fun t x => (W t x,G t x)) := fun a b => (k a b).pair (h a b)

theorem SpaceOrder.mul (k : SpaceOrder j u) (h : SpaceOrder j v) :
    SpaceOrder j (fun t x => u t x * v t x) := fun a b => (k a b).smul (h a b)

theorem zero_order (k : Continuous (Function.uncurry W)) : SpaceOrder 0 W :=
  fun a b => slab_zero (limit_strip k a b)

theorem higher_order {U : ℝ → ℝ → E} (k : Continuous (Function.uncurry W))
    (d : ∀ t x, HasDerivAt (W t) (U t x) x) (s : SpaceOrder j U) :
    SpaceOrder (j+1) W :=
  fun a b => slab_succ (limit_strip k a b) (fun t _ => d t) (s a b)

theorem SpaceOrder.primitive [CompleteSpace E] (k : SpaceOrder j W) :
    SpaceOrder j (fun t x => ∫ s in (0:ℝ)..t, W s x) := by
  have c {W : ℝ → ℝ → E} (v : Continuous (Function.uncurry W)) :
      Continuous (Function.uncurry (fun t x => ∫ s in (0:ℝ)..t, W s x)) :=
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ:=volume) (a₀:=0) (f:=fun x s => W s x)
      (v.comp (continuous_snd.prodMk continuous_fst))).comp
        (continuous_snd.prodMk continuous_fst)
  induction j generalizing W with
  | zero => exact zero_order (c k.cont)
  | succ j ih =>
    have v := k.partial.cont
    have r := ih k.partial
    exact higher_order (c k.cont) (fun t x => Evolution.fixed_deriv
      (k.cont.comp (continuous_snd.prodMk continuous_fst))
      (v.comp (continuous_snd.prodMk continuous_fst))
      (fun y s => k.d s y) 0 t x) r

end

/-! ## Characteristic diffeomorphisms for time-continuous spatially smooth drifts -/

section
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

structure Drift (v : ℝ → ℝ → ℝ) : Prop where
  space : ∀ j : ℕ, SpaceOrder j v
  cycle : ∀ t : ℝ, Function.Periodic (v t) (2*π)

structure Labels (v q : ℝ → ℝ → ℝ) : Prop extends PathsOf v q where
  space : ∀ j : ℕ, SpaceOrder j q
  shift : ∀ t x, q t (x+2*π) = q t x + 2*π
  pos : ∀ t x, 0 < deriv (q t) x

theorem Drift.bounds (h : Drift v) : StripBounds v := by
  have d := h.space 1
  refine ⟨d.cont,fun T _ => ?_⟩
  obtain ⟨L,h₀⟩ := bounds_by_period d.cont h.cycle T
  obtain ⟨K,k⟩ := bounds_by_period d.partial.cont (fun t => cyclic_d (h.cycle t)) T
  exact ⟨L,K,fun t i => ⟨h₀ t i,lipschitzWith_of_nnnorm_deriv_le
    (fun x => (d.d t x).differentiableAt) (k t i)⟩⟩

/-- The time dependence can be merely continuous, even at the starting
point. Spatial smoothness of the field suffices for the label Jacobian. -/
theorem Drift.labels (h : Drift v) : ∃ q, Labels v q := by
  obtain ⟨q,k⟩ := h.bounds.solve
  have d := h.space 1
  have e := k.spatial d.partial.cont d.d
  refine ⟨q,k,?_,k.shift h.bounds h.cycle,fun t x => ?_⟩
  · intro j
    induction j with
    | zero => exact zero_order k.cont
    | succ j ih =>
      apply higher_order k.cont e
      exact (((h.space (j+1)).partial.read ih).primitive).map
        (H:=Real.exp) (fun _ _ => Real.contDiff_exp.contDiffAt)
  rw [(e t x).deriv]
  exact Real.exp_pos _

theorem Labels.diffeo (h : Labels v q) (t : ℝ) :
    Function.Bijective (q t) ∧ ContDiff ℝ ∞ (q t) :=
  ⟨⟨(strictMono_of_deriv_pos (h.pos t)).injective,
    onto_lift (h.cont.uncurry_left t) (h.shift t)⟩,
    contDiff_infty.mpr (fun n => (h.space n).slice t)⟩

end

/-! ## Joint regularity under a moving change of labels -/

section
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

open Departure.Strip

/-- A spatial derivative sends a weighted composition to the sum of two
weighted compositions. Time is a parameter in the inner evaluation. -/
inductive Terms (a b : ℝ) (j : ℕ) (q : ℝ → ℝ → ℝ) : (ℝ → ℝ → E) → Prop where
  | read {u : ℝ → ℝ → ℝ} {W : ℝ → ℝ → E} (h : Rows a b j u) (k : Rows a b j W) :
      Terms a b j q (fun t x => u t x • W t (q t x))
  | add {X Y : ℝ → ℝ → E} (h : Terms a b j q X) (k : Terms a b j q Y) :
      Terms a b j q (fun t x => X t x + Y t x)

variable (d : Rows a b j q)
include d

theorem Terms.joint (k : Terms a b j q W) :
    ContDiffOn ℝ j (rowsOf W) (strip a b) := by
  induction k with
  | add _ _ u v => exact u.add v
  | @read u f h l =>
    intro z p
    have m := (l.joint p.2 (q z.2 z.1)).comp z
      (f:=fun x : ℝ × ℝ => (q x.2 x.1,x.2))
      ((d.joint p.2 z.1).prodMk contDiffAt_snd)
    exact ((h.joint p.2 z.1).smul m).contDiffWithinAt

theorem Terms.step (k : Terms a b j q W) :
    ∃ Y, Terms a b j q Y ∧ Along (strip a b) (rowsOf W) (rowsOf Y) := by
  induction k with
  | add _ _ u v =>
    obtain ⟨X,x,f⟩ := u
    obtain ⟨Y,y,g⟩ := v
    exact ⟨_,x.add y,fun z p => (f z p).add (g z p)⟩
  | @read u f h l =>
    refine ⟨_,(Terms.read h.partial l).add
      (Terms.read (h.mul d.partial) l.partial),fun z p => ?_⟩
    have e := (l.layer.next 0 (q z.2 z.1,z.2) ⟨mem_univ _,p.2⟩).scomp z.1 (d.layer.next 0 z p)
    apply ((h.layer.next 0 z p).smul e).congr_deriv
    rw [smul_smul,add_comm]
    rfl

theorem Terms.all (k : Terms a b j q W) (i : ℕ) :
    ContDiffOn ℝ j (ampD^[i] (rowsOf W)) (strip a b) ∧
      Along (strip a b) (ampD^[i] (rowsOf W)) (ampD^[i+1] (rowsOf W)) := by
  induction i generalizing W with
  | zero =>
    obtain ⟨_,_,e⟩ := k.step d
    exact ⟨k.joint d,fun z p => (e z p).differentiableAt.hasDerivAt⟩
  | succ i ih =>
    obtain ⟨Y,v,h⟩ := k.step d
    have e : EqOn (ampD (rowsOf W)) (rowsOf Y) (strip a b) := fun z p => (h z p).deriv
    obtain ⟨l,r⟩ := ih v
    exact ⟨l.congr (ampD_iter_congr open_strip e i),
      r.congr open_strip (ampD_iter_congr open_strip e i) (ampD_iter_congr open_strip e (i+1))⟩

theorem row_read (k : Rows a b j W) :
    Rows a b j (fun t x => W t (q t x)) := by
  have c := Terms.read (q:=q) (Rows.const (1:ℝ)) k
  simp only [one_smul] at c
  exact ⟨fun i => (c.all d i).1,fun i => (c.all d i).2⟩

end

/-! ## All-order characteristics on the open interval of smooth time dependence -/

section
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

theorem Labels.rows (e : Labels v q) (k : ∀ i, Rows a b i v) (j : ℕ) :
    Rows a b j q := by
  induction j with
  | zero => exact start_rows fun c _ _ i => e.space i c b
  | succ i ih => exact ih.gain (row_read ih (k i)) (fun t _ => e.rate t)

theorem Labels.inside (e : Labels v q) (k : ∀ i, Rows a b i v)
    (i : t ∈ Ioo a b) (x : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry q) (t,x) :=
  Rows.finish (e.rows k) i x

theorem Labels.fixed (e : Labels v q) (k : ContDiff ℝ ∞ f)
    (d : ∀ x, 0 < deriv f x) (x : ℝ) :
    HasDerivAt (q t ∘ f) (deriv (q t) (f x) * deriv f x) x ∧
      0 < deriv (q t ∘ f) x := by
  have y := ((e.space 1).d t (f x)).comp x ((k.differentiable (by simp) x).hasDerivAt)
  exact ⟨y,y.deriv.symm ▸ mul_pos (e.pos _ _) (d _)⟩

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.SpaceOrder.cont
#print axioms MigrationGeometry.Carrier.AffineCell.SpaceOrder.primitive
#print axioms MigrationGeometry.Carrier.AffineCell.Drift.bounds
#print axioms MigrationGeometry.Carrier.AffineCell.Drift.labels
#print axioms MigrationGeometry.Carrier.AffineCell.Labels.diffeo
#print axioms MigrationGeometry.Carrier.AffineCell.row_read
#print axioms MigrationGeometry.Carrier.AffineCell.Labels.rows
#print axioms MigrationGeometry.Carrier.AffineCell.Labels.inside
#print axioms MigrationGeometry.Carrier.AffineCell.Labels.fixed
